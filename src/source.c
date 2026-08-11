/*
 * Tyrion Bootstrap Compiler
 * (c) 2026 Dennis Vink — https://drvink.com/
 * Project: https://github.com/dennisvink/
 * SPDX-License-Identifier: MIT
 */

#include "tyrionc.h"

#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct TyModuleGraphBuilder {
    const char *root_path;
    char **loaded_paths;
    size_t loaded_len;
    size_t loaded_cap;
    char **active_paths;
    size_t active_len;
    size_t active_cap;
    char **symbols;
    size_t symbol_len;
    size_t symbol_cap;
    char *text;
    size_t text_len;
    size_t text_cap;
    uint64_t hash;
    char *diagnostic;
    size_t diagnostic_cap;
} TyModuleGraphBuilder;

static void module_graph_set_error(TyModuleGraphBuilder *builder, const char *kind, const char *detail) {
    if (!builder || !builder->diagnostic || builder->diagnostic_cap == 0 || builder->diagnostic[0] != '\0') return;
    snprintf(builder->diagnostic, builder->diagnostic_cap, "%s: %s", kind, detail ? detail : "unknown");
}

static int module_graph_append(TyModuleGraphBuilder *builder, const char *data, size_t len) {
    if (!builder || (!data && len != 0)) return -1;
    if (builder->text_len + len + 1u > builder->text_cap) {
        size_t next = builder->text_cap == 0 ? 4096u : builder->text_cap;
        while (next < builder->text_len + len + 1u) {
            if (next > SIZE_MAX / 2u) return -1;
            next *= 2u;
        }
        char *text = (char *)realloc(builder->text, next);
        if (!text) return -1;
        builder->text = text;
        builder->text_cap = next;
    }
    if (len != 0) memcpy(builder->text + builder->text_len, data, len);
    builder->text_len += len;
    builder->text[builder->text_len] = '\0';
    return 0;
}

static void module_graph_hash_bytes(TyModuleGraphBuilder *builder, const char *data, size_t len) {
    for (size_t i = 0; i < len; i++) {
        builder->hash ^= (unsigned char)data[i];
        builder->hash *= UINT64_C(1099511628211);
    }
}

static bool string_vector_contains(char **items, size_t len, const char *value) {
    for (size_t i = 0; i < len; i++) {
        if (strcmp(items[i], value) == 0) return true;
    }
    return false;
}

static int string_vector_append(char ***items, size_t *len, size_t *cap, const char *value) {
    if (*len == *cap) {
        size_t next = *cap == 0 ? 16u : *cap * 2u;
        char **grown = (char **)realloc(*items, next * sizeof(char *));
        if (!grown) return -1;
        *items = grown;
        *cap = next;
    }
    (*items)[*len] = strdup(value);
    if (!(*items)[*len]) return -1;
    (*len)++;
    return 0;
}

static void string_vector_pop(char **items, size_t *len) {
    if (*len == 0) return;
    (*len)--;
    free(items[*len]);
    items[*len] = NULL;
}

static void string_vector_free(char **items, size_t len) {
    for (size_t i = 0; i < len; i++) free(items[i]);
    free(items);
}

static const char *skip_horizontal_space(const char *text) {
    while (*text == ' ' || *text == '\t') text++;
    return text;
}

static bool module_graph_top_level_symbol(const char *line, size_t len, char *out, size_t out_cap) {
    if (!line || len == 0 || line[0] == ' ' || line[0] == '\t') return false;
    const char *cursor = line;
    const char *end = line + len;
    if ((size_t)(end - cursor) > 4u && memcmp(cursor, "def ", 4u) == 0) cursor += 4;
    else if ((size_t)(end - cursor) > 6u && memcmp(cursor, "class ", 6u) == 0) cursor += 6;
    else return false;
    size_t name_len = 0;
    while (cursor < end && ((*cursor >= 'a' && *cursor <= 'z') || (*cursor >= 'A' && *cursor <= 'Z') || (*cursor >= '0' && *cursor <= '9') || *cursor == '_')) {
        if (name_len + 1u >= out_cap) return false;
        out[name_len++] = *cursor++;
    }
    out[name_len] = '\0';
    return name_len != 0;
}

static int module_graph_resolve(const char *root_path, const char *module_name, char *out, size_t out_cap) {
    const char *slash = strrchr(root_path, '/');
    size_t dir_len = slash ? (size_t)(slash - root_path) : 1u;
    const char *dir = slash ? root_path : ".";
    if (dir_len + 2u >= out_cap) return -1;
    memcpy(out, dir, dir_len);
    size_t len = dir_len;
    out[len++] = '/';
    for (const char *cursor = module_name; *cursor; cursor++) {
        if (len + 5u >= out_cap) return -1;
        out[len++] = *cursor == '.' ? '/' : *cursor;
    }
    memcpy(out + len, ".ty", 4u);
    return 0;
}

static bool module_graph_import_name(const char *line, size_t len, char *out, size_t out_cap) {
    const char *cursor = skip_horizontal_space(line);
    const char *end = line + len;
    if ((size_t)(end - cursor) >= 7u && memcmp(cursor, "import ", 7u) == 0) cursor += 7;
    else if ((size_t)(end - cursor) >= 5u && memcmp(cursor, "from ", 5u) == 0) cursor += 5;
    else return false;
    cursor = skip_horizontal_space(cursor);
    size_t name_len = 0;
    while (cursor < end && ((*cursor >= 'a' && *cursor <= 'z') || (*cursor >= 'A' && *cursor <= 'Z') || (*cursor >= '0' && *cursor <= '9') || *cursor == '_' || *cursor == '.')) {
        if (name_len + 1u >= out_cap) return false;
        out[name_len++] = *cursor++;
    }
    out[name_len] = '\0';
    return name_len != 0;
}

static bool module_graph_metadata_line(const char *line, size_t len) {
    const char *cursor = skip_horizontal_space(line);
    size_t remaining = len - (size_t)(cursor - line);
    if (remaining < 8u) return false;
    if (memcmp(cursor, "module ", 7u) != 0 && memcmp(cursor, "export ", 7u) != 0) return false;
    cursor += 7;
    return (*cursor >= 'a' && *cursor <= 'z') ||
           (*cursor >= 'A' && *cursor <= 'Z') ||
           *cursor == '_';
}

static int module_graph_visit(TyModuleGraphBuilder *builder, const char *path) {
    char canonical[PATH_MAX];
    if (!realpath(path, canonical)) {
        module_graph_set_error(builder, "missing module", path);
        return -1;
    }
    if (string_vector_contains(builder->active_paths, builder->active_len, canonical)) {
        module_graph_set_error(builder, "module cycle", canonical);
        return -1;
    }
    if (string_vector_contains(builder->loaded_paths, builder->loaded_len, canonical)) return 0;
    if (string_vector_append(&builder->active_paths, &builder->active_len, &builder->active_cap, canonical) != 0) return -1;

    TySource source;
    if (ty_source_read(canonical, &source) != 0) {
        string_vector_pop(builder->active_paths, &builder->active_len);
        module_graph_set_error(builder, "module read failed", canonical);
        return -1;
    }
    module_graph_hash_bytes(builder, canonical, strlen(canonical));
    module_graph_hash_bytes(builder, "\0", 1u);
    module_graph_hash_bytes(builder, source.text, source.len);

    char marker[PATH_MAX + 32u];
    int marker_len = snprintf(marker, sizeof(marker), "# module-source: %s\n", canonical);
    if (marker_len < 0 || (size_t)marker_len >= sizeof(marker) || module_graph_append(builder, marker, (size_t)marker_len) != 0) goto fail;

    size_t offset = 0;
    while (offset < source.len) {
        size_t line_start = offset;
        while (offset < source.len && source.text[offset] != '\n') offset++;
        size_t line_len = offset - line_start;
        if (offset < source.len) offset++;
        const char *line = source.text + line_start;
        char module_name[512];
        if (module_graph_import_name(line, line_len, module_name, sizeof(module_name))) {
            char module_path[PATH_MAX];
            if (module_graph_resolve(builder->root_path, module_name, module_path, sizeof(module_path)) != 0 || module_graph_visit(builder, module_path) != 0) goto fail;
            continue;
        }
        if (module_graph_metadata_line(line, line_len)) continue;
        char symbol[256];
        if (module_graph_top_level_symbol(line, line_len, symbol, sizeof(symbol))) {
            if (string_vector_contains(builder->symbols, builder->symbol_len, symbol)) {
                module_graph_set_error(builder, "duplicate module definition", symbol);
                goto fail;
            }
            if (string_vector_append(&builder->symbols, &builder->symbol_len, &builder->symbol_cap, symbol) != 0) goto fail;
        }
        if (module_graph_append(builder, line, line_len) != 0 || module_graph_append(builder, "\n", 1u) != 0) goto fail;
    }

    ty_source_free(&source);
    string_vector_pop(builder->active_paths, &builder->active_len);
    if (string_vector_append(&builder->loaded_paths, &builder->loaded_len, &builder->loaded_cap, canonical) != 0) return -1;
    return 0;

fail:
    ty_source_free(&source);
    string_vector_pop(builder->active_paths, &builder->active_len);
    if (!builder->diagnostic || builder->diagnostic[0] == '\0') module_graph_set_error(builder, "module graph allocation failed", canonical);
    return -1;
}

int ty_source_read(const char *path, TySource *out) {
    if (!path || !out) return -1;
    memset(out, 0, sizeof(*out));
    FILE *fp = fopen(path, "rb");
    if (!fp) return -1;
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return -1;
    }
    long size = ftell(fp);
    if (size < 0) {
        fclose(fp);
        return -1;
    }
    if (fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return -1;
    }
    char *buf = (char *)malloc((size_t)size + 1u);
    if (!buf) {
        fclose(fp);
        errno = ENOMEM;
        return -1;
    }
    size_t got = fread(buf, 1, (size_t)size, fp);
    if (ferror(fp)) {
        free(buf);
        fclose(fp);
        return -1;
    }
    fclose(fp);
    buf[got] = '\0';
    out->path = strdup(path);
    out->text = buf;
    out->len = got;
    if (!out->path) {
        ty_source_free(out);
        errno = ENOMEM;
        return -1;
    }
    return 0;
}

int ty_source_read_module_graph(const char *path, TySource *out, char *diagnostic, size_t diagnostic_cap) {
    if (!path || !out) return -1;
    memset(out, 0, sizeof(*out));
    if (diagnostic && diagnostic_cap != 0) diagnostic[0] = '\0';
    TyModuleGraphBuilder builder;
    memset(&builder, 0, sizeof(builder));
    builder.hash = UINT64_C(1469598103934665603);
    builder.root_path = path;
    builder.diagnostic = diagnostic;
    builder.diagnostic_cap = diagnostic_cap;

    int rc = module_graph_visit(&builder, path);
    if (rc == 0) {
        char hash_line[64];
        int hash_len = snprintf(hash_line, sizeof(hash_line), "# module-graph-hash: %016llx\n", (unsigned long long)builder.hash);
        if (hash_len < 0 || (size_t)hash_len >= sizeof(hash_line) || module_graph_append(&builder, hash_line, (size_t)hash_len) != 0) rc = -1;
    }
    if (rc == 0) {
        char canonical[PATH_MAX];
        if (!realpath(path, canonical)) rc = -1;
        else {
            out->path = strdup(canonical);
            out->text = builder.text;
            out->len = builder.text_len;
            builder.text = NULL;
            if (!out->path) rc = -1;
        }
    }
    if (rc != 0) ty_source_free(out);
    free(builder.text);
    string_vector_free(builder.loaded_paths, builder.loaded_len);
    string_vector_free(builder.active_paths, builder.active_len);
    string_vector_free(builder.symbols, builder.symbol_len);
    return rc;
}

void ty_source_free(TySource *source) {
    if (!source) return;
    free(source->path);
    free(source->text);
    memset(source, 0, sizeof(*source));
}
