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
#include <sys/stat.h>
#include <unistd.h>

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

typedef struct TyModuleGraphCacheDependency {
    char *path;
    unsigned long long size;
    long long mtime_ns;
    uint64_t content_hash;
} TyModuleGraphCacheDependency;

static long long module_graph_cache_mtime_ns(const struct stat *info) {
    return (long long)info->st_mtime;
}

static const char *module_graph_cache_context(void) {
    const char *context = getenv("TYRION_MODULE_GRAPH_CACHE_CONTEXT");
    return context && context[0] != '\0' ? context : "default";
}

static uint64_t module_graph_cache_hash(const char *text, const char *context) {
    uint64_t hash = UINT64_C(1469598103934665603);
    if (!text) text = "";
    if (!context) context = "default";
    for (const unsigned char *cursor = (const unsigned char *)text; *cursor; cursor++) {
        hash ^= *cursor;
        hash *= UINT64_C(1099511628211);
    }
    hash ^= 0xffu;
    hash *= UINT64_C(1099511628211);
    for (const unsigned char *cursor = (const unsigned char *)context; *cursor; cursor++) {
        hash ^= *cursor;
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

static const char *module_graph_cache_dir(void) {
    const char *dir = getenv("TYRION_MODULE_GRAPH_CACHE_DIR");
    return dir && dir[0] != '\0' ? dir : NULL;
}

static int module_graph_cache_path(const char *dir, const char *root, const char *context, char *out, size_t out_cap) {
    if (!dir || !root || !out || out_cap == 0) return -1;
    int written = snprintf(out, out_cap, "%s/%016llx.cache", dir,
                           (unsigned long long)module_graph_cache_hash(root, context));
    return written > 0 && (size_t)written < out_cap ? 0 : -1;
}

static int module_graph_cache_file_hash(const char *path, uint64_t *out_hash) {
    if (!path || !out_hash) return -1;
    FILE *fp = fopen(path, "rb");
    if (!fp) return -1;
    uint64_t hash = UINT64_C(1469598103934665603);
    unsigned char buffer[8192];
    size_t count = 0;
    while ((count = fread(buffer, 1u, sizeof(buffer), fp)) != 0) {
        for (size_t index = 0; index < count; index++) {
            hash ^= buffer[index];
            hash *= UINT64_C(1099511628211);
        }
    }
    int failed = ferror(fp);
    fclose(fp);
    if (failed) return -1;
    *out_hash = hash;
    return 0;
}

static int module_graph_cache_dependency_matches(const char *path, unsigned long long expected_size, long long expected_mtime_ns, uint64_t expected_hash) {
    struct stat info;
    if (!path || stat(path, &info) != 0) return 0;
    if ((unsigned long long)info.st_size != expected_size || module_graph_cache_mtime_ns(&info) != expected_mtime_ns) return 0;
    uint64_t actual_hash = 0;
    return module_graph_cache_file_hash(path, &actual_hash) == 0 && actual_hash == expected_hash;
}

static void module_graph_cache_dependencies_free(TyModuleGraphCacheDependency *deps, size_t count) {
    if (!deps) return;
    for (size_t index = 0; index < count; index++) free(deps[index].path);
    free(deps);
}

static int module_graph_cache_read(const char *cache_path, const char *root, const char *context, TySource *out) {
    FILE *fp = fopen(cache_path, "rb");
    if (!fp) return 0;
    char line[PATH_MAX + 128u];
    if (!fgets(line, sizeof(line), fp) || strcmp(line, "TYRION_MODULE_GRAPH_CACHE_V2\n") != 0) {
        fclose(fp);
        return 0;
    }
    if (!fgets(line, sizeof(line), fp) || strncmp(line, "root\t", 5u) != 0) {
        fclose(fp);
        return 0;
    }
    size_t root_len = strlen(line + 5u);
    if (root_len == 0 || line[5u + root_len - 1u] != '\n') {
        fclose(fp);
        return 0;
    }
    line[5u + root_len - 1u] = '\0';
    if (strcmp(line + 5u, root) != 0) {
        fclose(fp);
        return 0;
    }
    if (!fgets(line, sizeof(line), fp) || strncmp(line, "context\t", 8u) != 0) {
        fclose(fp);
        return 0;
    }
    size_t context_len = strlen(line + 8u);
    if (context_len == 0 || line[8u + context_len - 1u] != '\n') {
        fclose(fp);
        return 0;
    }
    line[8u + context_len - 1u] = '\0';
    if (strcmp(line + 8u, context ? context : "default") != 0) {
        fclose(fp);
        return 0;
    }
    if (!fgets(line, sizeof(line), fp) || strncmp(line, "deps\t", 5u) != 0) {
        fclose(fp);
        return 0;
    }
    char *end = NULL;
    unsigned long dependency_count = strtoul(line + 5u, &end, 10);
    if (!end || *end != '\n' || dependency_count > 65536u) {
        fclose(fp);
        return 0;
    }
    TyModuleGraphCacheDependency *deps = dependency_count == 0 ? NULL : calloc(dependency_count, sizeof(*deps));
    if (dependency_count != 0 && !deps) {
        fclose(fp);
        return 0;
    }
    for (unsigned long index = 0; index < dependency_count; index++) {
        if (!fgets(line, sizeof(line), fp) || strncmp(line, "dep\t", 4u) != 0) {
            module_graph_cache_dependencies_free(deps, index);
            fclose(fp);
            return 0;
        }
        char *cursor = line + 4u;
        char *size_end = NULL;
        unsigned long long size = strtoull(cursor, &size_end, 10);
        if (!size_end || *size_end != '\t') {
            module_graph_cache_dependencies_free(deps, index);
            fclose(fp);
            return 0;
        }
        cursor = size_end + 1;
        char *mtime_end = NULL;
        long long mtime_ns = strtoll(cursor, &mtime_end, 10);
        if (!mtime_end || *mtime_end != '\t') {
            module_graph_cache_dependencies_free(deps, index);
            fclose(fp);
            return 0;
        }
        cursor = mtime_end + 1;
        char *hash_end = NULL;
        unsigned long long content_hash = strtoull(cursor, &hash_end, 16);
        if (!hash_end || *hash_end != '\t') {
            module_graph_cache_dependencies_free(deps, index);
            fclose(fp);
            return 0;
        }
        cursor = hash_end + 1;
        size_t path_len = strlen(cursor);
        if (path_len == 0 || cursor[path_len - 1u] != '\n') {
            module_graph_cache_dependencies_free(deps, index);
            fclose(fp);
            return 0;
        }
        cursor[path_len - 1u] = '\0';
        deps[index].path = strdup(cursor);
        deps[index].size = size;
        deps[index].mtime_ns = mtime_ns;
        deps[index].content_hash = (uint64_t)content_hash;
        if (!deps[index].path) {
            module_graph_cache_dependencies_free(deps, index + 1u);
            fclose(fp);
            return 0;
        }
        if (!module_graph_cache_dependency_matches(deps[index].path, size, mtime_ns, deps[index].content_hash)) {
            module_graph_cache_dependencies_free(deps, dependency_count);
            fclose(fp);
            return 0;
        }
    }
    if (!fgets(line, sizeof(line), fp) || strncmp(line, "text\t", 5u) != 0) {
        module_graph_cache_dependencies_free(deps, dependency_count);
        fclose(fp);
        return 0;
    }
    unsigned long long text_len = strtoull(line + 5u, &end, 10);
    if (!end || *end != '\n' || text_len > SIZE_MAX - 1u) {
        module_graph_cache_dependencies_free(deps, dependency_count);
        fclose(fp);
        return 0;
    }
    char *text = malloc((size_t)text_len + 1u);
    if (!text || fread(text, 1u, (size_t)text_len, fp) != (size_t)text_len) {
        free(text);
        module_graph_cache_dependencies_free(deps, dependency_count);
        fclose(fp);
        return 0;
    }
    text[text_len] = '\0';
    out->path = strdup(root);
    out->text = text;
    out->len = (size_t)text_len;
    module_graph_cache_dependencies_free(deps, dependency_count);
    fclose(fp);
    return out->path ? 1 : (ty_source_free(out), 0);
}

static void module_graph_cache_write(const char *cache_path, const char *root, const char *context, const TyModuleGraphBuilder *builder) {
    if (!cache_path || !root || !builder || !builder->text) return;
    char temporary_path[PATH_MAX];
    int temporary_len = snprintf(temporary_path, sizeof(temporary_path), "%s.tmp.%ld", cache_path, (long)getpid());
    if (temporary_len <= 0 || (size_t)temporary_len >= sizeof(temporary_path)) return;
    FILE *fp = fopen(temporary_path, "wb");
    if (!fp) return;
    if (fprintf(fp, "TYRION_MODULE_GRAPH_CACHE_V2\nroot\t%s\ncontext\t%s\ndeps\t%zu\n", root,
                context ? context : "default", builder->loaded_len) < 0) {
        fclose(fp);
        remove(temporary_path);
        return;
    }
    for (size_t index = 0; index < builder->loaded_len; index++) {
        struct stat info;
        uint64_t content_hash = 0;
        if (stat(builder->loaded_paths[index], &info) != 0 ||
            module_graph_cache_file_hash(builder->loaded_paths[index], &content_hash) != 0 ||
            fprintf(fp, "dep\t%llu\t%lld\t%016llx\t%s\n", (unsigned long long)info.st_size,
                    module_graph_cache_mtime_ns(&info), (unsigned long long)content_hash, builder->loaded_paths[index]) < 0) {
            fclose(fp);
            remove(temporary_path);
            return;
        }
    }
    if (fprintf(fp, "text\t%zu\n", builder->text_len) < 0 ||
        fwrite(builder->text, 1u, builder->text_len, fp) != builder->text_len) {
        fclose(fp);
        remove(temporary_path);
        return;
    }
    if (fclose(fp) != 0 || rename(temporary_path, cache_path) != 0) remove(temporary_path);
}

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
    /* The portable core module is a repository-level builtin.  The C
     * bootstrap has no Tyrion evaluator with which to materialize the
     * compiler's builtin-module table, so resolve an explicit `import core`
     * against the checked-out modules directory. */
    if (strcmp(module_name, "core") == 0) {
        const char suffix[] = "/modules/core.ty";
        if (dir_len + sizeof(suffix) > out_cap) return -1;
        memcpy(out, dir, dir_len);
        memcpy(out + dir_len, suffix, sizeof(suffix));
        FILE *probe = fopen(out, "rb");
        if (probe) {
            fclose(probe);
            return 0;
        }
    }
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
    char canonical_root[PATH_MAX];
    if (!realpath(path, canonical_root)) {
        if (diagnostic && diagnostic_cap != 0) snprintf(diagnostic, diagnostic_cap, "missing module: %s", path);
        return -1;
    }
    const char *cache_dir = module_graph_cache_dir();
    const char *cache_context = module_graph_cache_context();
    char cache_path[PATH_MAX];
    int cache_enabled = cache_dir && module_graph_cache_path(cache_dir, canonical_root, cache_context, cache_path, sizeof(cache_path)) == 0;
    if (cache_enabled) {
        int cache_hit = module_graph_cache_read(cache_path, canonical_root, cache_context, out);
        if (getenv("TYRION_MODULE_GRAPH_CACHE_STATS")) {
            fprintf(stderr, "module-graph-cache %s root=%s\n", cache_hit ? "hit" : "miss", canonical_root);
        }
        if (cache_hit) return 0;
    }
    TyModuleGraphBuilder builder;
    memset(&builder, 0, sizeof(builder));
    builder.hash = UINT64_C(1469598103934665603);
    builder.root_path = canonical_root;
    builder.diagnostic = diagnostic;
    builder.diagnostic_cap = diagnostic_cap;

    int rc = module_graph_visit(&builder, path);
    if (rc == 0) {
        char hash_line[64];
        int hash_len = snprintf(hash_line, sizeof(hash_line), "# module-graph-hash: %016llx\n", (unsigned long long)builder.hash);
        if (hash_len < 0 || (size_t)hash_len >= sizeof(hash_line) || module_graph_append(&builder, hash_line, (size_t)hash_len) != 0) rc = -1;
    }
    if (rc == 0) {
        if (cache_enabled) module_graph_cache_write(cache_path, canonical_root, cache_context, &builder);
        out->path = strdup(canonical_root);
        out->text = builder.text;
        out->len = builder.text_len;
        builder.text = NULL;
        if (!out->path) rc = -1;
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
