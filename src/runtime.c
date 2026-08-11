/*
 * Tyrion Bootstrap Compiler
 * (c) 2026 Dennis Vink — https://drvink.com/
 * Project: https://github.com/dennisvink/
 * SPDX-License-Identifier: MIT
 */

#include "tyrionc.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct TyWriter {
    FILE *file;
    char *memory;
    size_t memory_capacity;
    bool memory_backed;
    size_t refcount;
    size_t bytes_written;
    bool failed;
    bool closed;
    bool x86_backend;
    TyString path;
};

struct TyAstBuilder {
    size_t refcount;
    TyValue lanes[2];
    TyTokenRecordValue *tokens;
    size_t token_len;
    size_t token_cap;
};

typedef struct TyRuntimeStats {
    bool enabled;
    size_t function_lookups;
    size_t function_lookup_probes;
    size_t function_calls;
    size_t function_range_lookups;
    size_t value_clones;
    size_t string_clones;
    size_t string_clone_bytes;
    size_t list_clones;
    size_t dict_clones;
    size_t string_growths;
    size_t string_growth_bytes_moved;
    size_t writer_appends;
    size_t writer_bytes;
} TyRuntimeStats;

static TyRuntimeStats g_runtime_stats;

static void ty_runtime_stats_print(void) {
    if (!g_runtime_stats.enabled) return;
    fprintf(stderr,
            "tyrion_bootstrap_stats function_lookups=%zu function_lookup_probes=%zu "
            "function_calls=%zu function_range_lookups=%zu value_clones=%zu "
            "string_clones=%zu string_clone_bytes=%zu list_clones=%zu dict_clones=%zu "
            "string_growths=%zu string_growth_bytes_moved=%zu writer_appends=%zu writer_bytes=%zu\n",
            g_runtime_stats.function_lookups,
            g_runtime_stats.function_lookup_probes,
            g_runtime_stats.function_calls,
            g_runtime_stats.function_range_lookups,
            g_runtime_stats.value_clones,
            g_runtime_stats.string_clones,
            g_runtime_stats.string_clone_bytes,
            g_runtime_stats.list_clones,
            g_runtime_stats.dict_clones,
            g_runtime_stats.string_growths,
            g_runtime_stats.string_growth_bytes_moved,
            g_runtime_stats.writer_appends,
            g_runtime_stats.writer_bytes);
}

void ty_runtime_stats_init(void) {
    const char *enabled = getenv("TYRION_BOOTSTRAP_STATS");
    if (!enabled || strcmp(enabled, "1") != 0 || g_runtime_stats.enabled) return;
    g_runtime_stats.enabled = true;
    atexit(ty_runtime_stats_print);
}

void ty_runtime_stats_note_function_lookup(size_t probes) {
    if (!g_runtime_stats.enabled) return;
    g_runtime_stats.function_lookups++;
    g_runtime_stats.function_lookup_probes += probes;
}

void ty_runtime_stats_note_function_call(void) {
    if (g_runtime_stats.enabled) g_runtime_stats.function_calls++;
}

void ty_runtime_stats_note_function_range_lookup(void) {
    if (g_runtime_stats.enabled) g_runtime_stats.function_range_lookups++;
}

void ty_runtime_stats_note_value_clone(TyValueKind kind, size_t string_bytes) {
    if (!g_runtime_stats.enabled) return;
    g_runtime_stats.value_clones++;
    if (kind == TY_VALUE_STRING) {
        g_runtime_stats.string_clones++;
        g_runtime_stats.string_clone_bytes += string_bytes;
    } else if (kind == TY_VALUE_LIST) {
        g_runtime_stats.list_clones++;
    } else if (kind == TY_VALUE_DICT) {
        g_runtime_stats.dict_clones++;
    }
}

void ty_runtime_stats_note_string_growth(size_t bytes_moved) {
    if (!g_runtime_stats.enabled) return;
    g_runtime_stats.string_growths++;
    g_runtime_stats.string_growth_bytes_moved += bytes_moved;
}

TyString ty_string_copy(const char *data, size_t len) {
    TyString out;
    out.data = (char *)malloc(len + 1u);
    out.len = 0;
    if (!out.data) return out;
    if (len != 0) memcpy(out.data, data, len);
    out.data[len] = '\0';
    out.len = len;
    return out;
}

TyString ty_string_from_cstr(const char *data) {
    if (!data) return ty_string_copy("", 0);
    return ty_string_copy(data, strlen(data));
}

void ty_string_free(TyString *s) {
    if (!s) return;
    free(s->data);
    s->data = NULL;
    s->len = 0;
}

bool ty_string_contains(TyString haystack, TyString needle) {
    if (needle.len == 0) return true;
    if (!haystack.data || !needle.data || needle.len > haystack.len) return false;
    return strstr(haystack.data, needle.data) != NULL;
}

bool ty_string_starts_with(TyString value, TyString prefix) {
    if (prefix.len > value.len || !value.data || !prefix.data) return false;
    return memcmp(value.data, prefix.data, prefix.len) == 0;
}

bool ty_string_ends_with(TyString value, TyString suffix) {
    if (suffix.len > value.len || !value.data || !suffix.data) return false;
    return memcmp(value.data + value.len - suffix.len, suffix.data, suffix.len) == 0;
}

TyString ty_string_strip(TyString value) {
    if (!value.data) return ty_string_copy("", 0);
    size_t start = 0;
    size_t end = value.len;
    while (start < end && isspace((unsigned char)value.data[start])) start++;
    while (end > start && isspace((unsigned char)value.data[end - 1])) end--;
    return ty_string_copy(value.data + start, end - start);
}

TyValue ty_none(void) {
    TyValue v;
    memset(&v, 0, sizeof(v));
    v.kind = TY_VALUE_NONE;
    return v;
}

TyValue ty_bool(bool value) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_BOOL;
    v.as.b = value;
    return v;
}

TyValue ty_int(int64_t value) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_INT;
    v.as.i = value;
    return v;
}

TyValue ty_float(double value) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_FLOAT;
    v.as.f = value;
    return v;
}

TyValue ty_string_value(TyString value) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_STRING;
    v.as.s = value;
    return v;
}

TyValue ty_list(void) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_LIST;
    return v;
}

TyValue ty_dict(void) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_DICT;
    return v;
}

TyValue ty_ast_record(void) {
    TyValue value = ty_dict();
    value.kind = TY_VALUE_AST_RECORD;
    return value;
}

typedef struct TyAstSchema {
    const char *kind;
    const char *fields;
} TyAstSchema;

/* Canonical semantic AST schema shared by source constructors and the native
 * parser. Physical generated records use numeric fields, but no producer may
 * invent a semantic kind/field combination outside this table. */
static const TyAstSchema TY_AST_SCHEMAS[] = {
    {"none", "value"}, {"bool", "value"}, {"int", "value"},
    {"float", "value"}, {"string", "value"}, {"var", "value"},
    {"error", "value"}, {"binary", "op,left,right"},
    {"unary", "op,value"}, {"list", "items"}, {"tuple", "items"},
    {"set", "items"}, {"dict", "entries"}, {"dict_entry", "key,value"},
    {"branch", "condition,body"}, {"unpack_target", "name,star"},
    {"call", "callee,args"}, {"method_call", "receiver,name,args"},
    {"attr", "receiver,name"}, {"index", "receiver,index"},
    {"slice", "receiver,start,stop"}, {"kwarg", "name,value"},
    {"lambda", "params,body"},
    {"comprehension", "out_kind,expr,key,value,target,iterable,condition"},
    {"assign", "target,name,value"}, {"unpack", "targets"},
    {"return", "value"}, {"raise", "value"}, {"yield", "value"},
    {"expr", "value"}, {"if", "condition,body,elifs,else_body"},
    {"while", "condition,body"}, {"for", "targets,iterable,body"},
    {"with", "resource,name,body"},
    {"try", "body,except_name,except_binding,except_body,finally_body"},
    {"break", ""}, {"continue", ""}, {"class", "name,body"},
    {"function", "name,params,body"},
    {"parameter", "name,has_default,default"},
    {"module", "name"}, {"import", "name"}, {"export", "name"},
    {"program", "items"},
};

static const TyAstSchema *ty_ast_schema_find(const char *kind, size_t len) {
    if (!kind) return NULL;
    for (size_t i = 0; i < sizeof(TY_AST_SCHEMAS) / sizeof(TY_AST_SCHEMAS[0]); i++) {
        size_t expected = strlen(TY_AST_SCHEMAS[i].kind);
        if (expected == len && memcmp(kind, TY_AST_SCHEMAS[i].kind, len) == 0) return &TY_AST_SCHEMAS[i];
    }
    return NULL;
}

bool ty_ast_kind_known(const char *kind, size_t len) {
    return ty_ast_schema_find(kind, len) != NULL;
}

static bool comma_field_contains(const char *fields, const char *field) {
    size_t wanted = strlen(field);
    const char *cursor = fields;
    while (cursor && *cursor) {
        const char *end = strchr(cursor, ',');
        size_t len = end ? (size_t)(end - cursor) : strlen(cursor);
        if (len == wanted && memcmp(cursor, field, len) == 0) return true;
        cursor = end ? end + 1 : NULL;
    }
    return false;
}

bool ty_ast_field_allowed(const TyValue *record, const char *field) {
    if (!record || record->kind != TY_VALUE_AST_RECORD || !field) return false;
    if (strcmp(field, "kind") == 0 || strcmp(field, "items") == 0) return true;
    const TyValue *kind = ty_dict_get_const(record, "kind");
    if (!kind || kind->kind != TY_VALUE_STRING || !kind->as.s.data) return false;
    if (kind->as.s.len == strlen("program") &&
        memcmp(kind->as.s.data, "program", strlen("program")) == 0 &&
        (strcmp(field, "@canonical") == 0 || strncmp(field, "@fn:", 4) == 0)) return true;
    const TyAstSchema *schema = ty_ast_schema_find(kind->as.s.data, kind->as.s.len);
    return schema && comma_field_contains(schema->fields, field);
}

TyValue ty_file_value(TyString path, TyString mode) {
    TyValue v = ty_none();
    v.kind = TY_VALUE_FILE;
    v.as.file.path = path;
    v.as.file.mode = mode;
    v.as.file.offset = 0;
    v.as.file.stream = NULL;
    return v;
}

TyValue ty_object_value(TyString class_name) {
    TyValue v = ty_none();
    TyObject *object = (TyObject *)calloc(1, sizeof(TyObject));
    if (!object) {
        ty_string_free(&class_name);
        return v;
    }
    object->refcount = 1;
    object->class_name = class_name;
    object->attrs = ty_dict();
    v.kind = TY_VALUE_OBJECT;
    v.as.object = object;
    return v;
}

TyValue ty_writer_open(TyString path) {
    TyValue value = ty_none();
    if (!path.data) {
        ty_string_free(&path);
        return value;
    }
    TyWriter *writer = (TyWriter *)calloc(1, sizeof(TyWriter));
    if (!writer) {
        ty_string_free(&path);
        return value;
    }
    writer->file = fopen(path.data, "wb");
    if (!writer->file) {
        free(writer);
        ty_string_free(&path);
        return value;
    }
    writer->refcount = 1;
    writer->path = path;
    value.kind = TY_VALUE_WRITER;
    value.as.writer = writer;
    return value;
}

TyValue ty_writer_open_memory(void) {
    TyValue value = ty_none();
    TyWriter *writer = (TyWriter *)calloc(1, sizeof(TyWriter));
    if (!writer) return value;
    writer->refcount = 1;
    writer->memory_backed = true;
    value.kind = TY_VALUE_WRITER;
    value.as.writer = writer;
    return value;
}

int ty_writer_append(TyValue *value, TyString text) {
    if (!value || value->kind != TY_VALUE_WRITER || !value->as.writer) return -1;
    TyWriter *writer = value->as.writer;
    if (writer->closed || writer->failed) return -1;
    if (text.len > SIZE_MAX - writer->bytes_written) {
        writer->failed = true;
        return -1;
    }
    if (g_runtime_stats.enabled) {
        g_runtime_stats.writer_appends++;
        g_runtime_stats.writer_bytes += text.len;
    }
    if (writer->memory_backed) {
        size_t needed = writer->bytes_written + text.len + 1u;
        if (needed > writer->memory_capacity) {
            size_t capacity = writer->memory_capacity ? writer->memory_capacity : 4096u;
            while (capacity < needed) {
                if (capacity > SIZE_MAX / 2u) {
                    capacity = needed;
                    break;
                }
                capacity *= 2u;
            }
            char *grown = (char *)realloc(writer->memory, capacity);
            if (!grown) {
                writer->failed = true;
                return -1;
            }
            writer->memory = grown;
            writer->memory_capacity = capacity;
        }
        if (text.len) memcpy(writer->memory + writer->bytes_written, text.data, text.len);
        writer->bytes_written += text.len;
        writer->memory[writer->bytes_written] = '\0';
        return 0;
    }
    if (!writer->file) return -1;
    size_t written = text.len == 0 ? 0 : fwrite(text.data, 1, text.len, writer->file);
    if (written != text.len) {
        writer->failed = true;
        return -1;
    }
    writer->bytes_written += written;
    return 0;
}

int ty_writer_close(TyValue *value) {
    if (!value || value->kind != TY_VALUE_WRITER || !value->as.writer) return -1;
    TyWriter *writer = value->as.writer;
    if (writer->closed) return writer->failed ? -1 : 0;
    writer->closed = true;
    if (writer->memory_backed) return writer->failed ? -1 : 0;
    if (!writer->file) {
        writer->failed = true;
        return -1;
    }
    if (fflush(writer->file) != 0 || fclose(writer->file) != 0) writer->failed = true;
    writer->file = NULL;
    return writer->failed ? -1 : 0;
}

size_t ty_writer_bytes(const TyValue *value) {
    return value && value->kind == TY_VALUE_WRITER && value->as.writer ? value->as.writer->bytes_written : 0;
}

TyString ty_writer_text(const TyValue *value) {
    if (!value || value->kind != TY_VALUE_WRITER || !value->as.writer) {
        return ty_string_copy("", 0);
    }
    TyWriter *writer = value->as.writer;
    if (!writer->memory_backed || writer->failed) return ty_string_copy("", 0);
    return ty_string_copy(writer->memory ? writer->memory : "", writer->bytes_written);
}

int ty_writer_set_x86_backend(TyValue *value, bool enabled) {
    if (!value || value->kind != TY_VALUE_WRITER || !value->as.writer) return -1;
    if (value->as.writer->closed || value->as.writer->failed) return -1;
    value->as.writer->x86_backend = enabled;
    return 0;
}

bool ty_writer_is_x86_backend(const TyValue *value) {
    return value && value->kind == TY_VALUE_WRITER && value->as.writer &&
           value->as.writer->x86_backend;
}

bool ty_writer_failed(const TyValue *value) {
    return !value || value->kind != TY_VALUE_WRITER || !value->as.writer || value->as.writer->failed;
}

int ty_writer_chunks(const TyValue *value, size_t chunk_size, TyValue *out) {
    if (!out || !value || value->kind != TY_VALUE_WRITER || !value->as.writer || chunk_size == 0) return -1;
    const TyWriter *writer = value->as.writer;
    if (!writer->memory_backed || writer->failed) return -1;
    TyValue chunks = ty_list();
    for (size_t offset = 0; offset < writer->bytes_written; offset += chunk_size) {
        size_t len = writer->bytes_written - offset;
        if (len > chunk_size) len = chunk_size;
        TyValue chunk = ty_string_value(ty_string_copy(writer->memory + offset, len));
        if (!chunk.as.s.data || ty_list_append(&chunks, chunk) != 0) {
            ty_value_free(&chunk);
            ty_value_free(&chunks);
            return -1;
        }
    }
    *out = chunks;
    return 0;
}

static TyExpr *ty_expr_clone_internal(const TyExpr *expr) {
    if (!expr) return NULL;
    TyExpr *out = (TyExpr *)calloc(1, sizeof(TyExpr));
    if (!out) return NULL;
    out->kind = expr->kind;
    out->text = ty_string_copy(expr->text.data ? expr->text.data : "", expr->text.len);
    out->op = expr->op;
    out->int_value = expr->int_value;
    out->float_value = expr->float_value;
    out->bool_value = expr->bool_value;
    out->left = ty_expr_clone_internal(expr->left);
    out->right = ty_expr_clone_internal(expr->right);
    if ((expr->left && !out->left) || (expr->right && !out->right)) {
        ty_expr_free(out);
        return NULL;
    }
    for (size_t i = 0; i < expr->children.len; i++) {
        if (out->children.len == out->children.cap) {
            size_t next = out->children.cap == 0 ? 4 : out->children.cap * 2;
            TyExpr **items = (TyExpr **)realloc(out->children.items, next * sizeof(TyExpr *));
            if (!items) {
                ty_expr_free(out);
                return NULL;
            }
            out->children.items = items;
            out->children.cap = next;
        }
        out->children.items[out->children.len] = ty_expr_clone_internal(expr->children.items[i]);
        if (!out->children.items[out->children.len]) {
            ty_expr_free(out);
            return NULL;
        }
        out->children.len++;
    }
    return out;
}

TyExpr *ty_expr_clone(const TyExpr *expr) {
    return ty_expr_clone_internal(expr);
}

TyValue ty_value_clone(const TyValue *value) {
    if (!value) return ty_none();
    ty_runtime_stats_note_value_clone(value->kind, value->kind == TY_VALUE_STRING ? value->as.s.len : 0);
    switch (value->kind) {
        case TY_VALUE_NONE: return ty_none();
        case TY_VALUE_BOOL: return ty_bool(value->as.b);
        case TY_VALUE_INT: return ty_int(value->as.i);
        case TY_VALUE_FLOAT: return ty_float(value->as.f);
        case TY_VALUE_STRING: return ty_string_value(ty_string_copy(value->as.s.data, value->as.s.len));
        case TY_VALUE_LIST: {
            TyValue out = ty_list();
            for (size_t i = 0; i < value->as.list.len; i++) {
                if (ty_list_append(&out, ty_value_clone(&value->as.list.items[i])) != 0) {
                    ty_value_free(&out);
                    return ty_none();
                }
            }
            return out;
        }
        case TY_VALUE_DICT:
        case TY_VALUE_AST_RECORD: {
            TyValue out = value->kind == TY_VALUE_AST_RECORD ? ty_ast_record() : ty_dict();
            for (size_t i = 0; i < value->as.dict.len; i++) {
                if (ty_dict_set(&out, value->as.dict.items[i].key.data, ty_value_clone(value->as.dict.items[i].value)) != 0) {
                    ty_value_free(&out);
                    return ty_none();
                }
            }
            return out;
        }
        case TY_VALUE_FILE: {
            TyValue out = ty_file_value(ty_string_copy(value->as.file.path.data, value->as.file.path.len),
                                        ty_string_copy(value->as.file.mode.data, value->as.file.mode.len));
            out.as.file.offset = value->as.file.offset;
            out.as.file.stream = value->as.file.stream;
            if (out.as.file.stream && out.as.file.stream->refcount < SIZE_MAX) out.as.file.stream->refcount++;
            return out;
        }
        case TY_VALUE_LAMBDA: {
            TyValue out = ty_none();
            out.kind = TY_VALUE_LAMBDA;
            out.as.lambda.param = ty_string_copy(value->as.lambda.param.data, value->as.lambda.param.len);
            out.as.lambda.body = ty_expr_clone_internal(value->as.lambda.body);
            if (!out.as.lambda.param.data || (value->as.lambda.body && !out.as.lambda.body)) {
                ty_value_free(&out);
                return ty_none();
            }
            return out;
        }
        case TY_VALUE_OBJECT:
            if (value->as.object) value->as.object->refcount++;
            {
                TyValue out = *value;
                out.borrowed = false;
                return out;
            }
        case TY_VALUE_EXT: {
            TyValue out = ty_none();
            out.kind = TY_VALUE_EXT;
            out.as.ext = ty_ext_retain(value->as.ext);
            return out;
        }
        case TY_VALUE_WRITER:
            if (value->as.writer && value->as.writer->refcount < SIZE_MAX) value->as.writer->refcount++;
            {
                TyValue out = *value;
                out.borrowed = false;
                return out;
            }
        case TY_VALUE_AST_BUILDER:
            if (value->as.ast_builder && value->as.ast_builder->refcount < SIZE_MAX) {
                value->as.ast_builder->refcount++;
            }
            {
                TyValue out = *value;
                out.borrowed = false;
                return out;
            }
        case TY_VALUE_TOKEN_RECORD: {
            TyValue out = ty_none();
            out.kind = TY_VALUE_TOKEN_RECORD;
            out.as.token.kind = ty_string_copy(value->as.token.kind.data, value->as.token.kind.len);
            out.as.token.text = ty_string_copy(value->as.token.text.data, value->as.token.text.len);
            out.as.token.line = value->as.token.line;
            out.as.token.column = value->as.token.column;
            if (!out.as.token.kind.data || !out.as.token.text.data) {
                ty_value_free(&out);
                return ty_none();
            }
            return out;
        }
    }
    return ty_none();
}

void ty_value_init(TyValue *value) {
    if (value) *value = ty_none();
}

int ty_value_copy(TyValue *dst, const TyValue *src) {
    if (!dst || !src || dst == src) return dst == src ? 0 : -1;
    TyValue copy = ty_value_clone(src);
    if (src->kind != TY_VALUE_NONE && copy.kind == TY_VALUE_NONE) return -1;
    ty_value_free(dst);
    *dst = copy;
    return 0;
}

int ty_value_move(TyValue *dst, TyValue *src) {
    if (!dst || !src || dst == src) return dst == src ? 0 : -1;
    if (ty_value_detach(src) != 0) return -1;
    ty_value_free(dst);
    *dst = *src;
    *src = ty_none();
    return 0;
}

void ty_value_release(TyValue *value) {
    ty_value_free(value);
}

int ty_value_detach(TyValue *value) {
    if (!value || !value->borrowed) return 0;
    TyValue detached = ty_value_clone(value);
    if (value->kind != TY_VALUE_NONE && detached.kind == TY_VALUE_NONE) return -1;
    *value = detached;
    return 0;
}

void ty_value_free(TyValue *value) {
    if (!value) return;
    if (value->borrowed) {
        *value = ty_none();
        return;
    }
    if (value->kind == TY_VALUE_STRING) {
        ty_string_free(&value->as.s);
    } else if (value->kind == TY_VALUE_LIST) {
        for (size_t i = 0; i < value->as.list.len; i++) {
            ty_value_free(&value->as.list.items[i]);
        }
        free(value->as.list.items);
    } else if (value->kind == TY_VALUE_DICT || value->kind == TY_VALUE_AST_RECORD) {
        for (size_t i = 0; i < value->as.dict.len; i++) {
            ty_string_free(&value->as.dict.items[i].key);
            if (value->as.dict.items[i].value) {
                ty_value_free(value->as.dict.items[i].value);
                free(value->as.dict.items[i].value);
            }
        }
        free(value->as.dict.items);
    } else if (value->kind == TY_VALUE_FILE) {
        if (value->as.file.stream) {
            if (value->as.file.stream->refcount > 0) value->as.file.stream->refcount--;
            if (value->as.file.stream->refcount == 0) {
                if (value->as.file.stream->handle) fclose((FILE *)value->as.file.stream->handle);
                free(value->as.file.stream);
            }
        }
        ty_string_free(&value->as.file.path);
        ty_string_free(&value->as.file.mode);
    } else if (value->kind == TY_VALUE_LAMBDA) {
        ty_string_free(&value->as.lambda.param);
        ty_expr_free(value->as.lambda.body);
    } else if (value->kind == TY_VALUE_OBJECT && value->as.object) {
        if (value->as.object->refcount > 0) value->as.object->refcount--;
        if (value->as.object->refcount == 0) {
            ty_string_free(&value->as.object->class_name);
            ty_value_free(&value->as.object->attrs);
            free(value->as.object);
        }
    } else if (value->kind == TY_VALUE_EXT) {
        ty_ext_unload(value->as.ext);
    } else if (value->kind == TY_VALUE_WRITER && value->as.writer) {
        TyWriter *writer = value->as.writer;
        if (writer->refcount > 0) writer->refcount--;
        if (writer->refcount == 0) {
            if (!writer->closed && writer->file) {
                if (fflush(writer->file) != 0 || fclose(writer->file) != 0) writer->failed = true;
                writer->file = NULL;
                writer->closed = true;
            }
            ty_string_free(&writer->path);
            free(writer->memory);
            free(writer);
        }
    } else if (value->kind == TY_VALUE_AST_BUILDER && value->as.ast_builder) {
        TyAstBuilder *builder = value->as.ast_builder;
        if (builder->refcount > 0) builder->refcount--;
        if (builder->refcount == 0) {
            ty_value_free(&builder->lanes[0]);
            ty_value_free(&builder->lanes[1]);
            for (size_t i = 0; i < builder->token_len; i++) {
                ty_string_free(&builder->tokens[i].kind);
                ty_string_free(&builder->tokens[i].text);
            }
            free(builder->tokens);
            free(builder);
        }
    } else if (value->kind == TY_VALUE_TOKEN_RECORD) {
        ty_string_free(&value->as.token.kind);
        ty_string_free(&value->as.token.text);
    }
    *value = ty_none();
}

bool ty_value_truthy(const TyValue *value) {
    if (!value) return false;
    switch (value->kind) {
        case TY_VALUE_NONE: return false;
        case TY_VALUE_BOOL: return value->as.b;
        case TY_VALUE_INT: return value->as.i != 0;
        case TY_VALUE_FLOAT: return value->as.f != 0.0;
        case TY_VALUE_STRING: return value->as.s.len != 0;
        case TY_VALUE_LIST: return value->as.list.len != 0;
        case TY_VALUE_DICT: return value->as.dict.len != 0;
        case TY_VALUE_FILE: return value->as.file.path.len != 0;
        case TY_VALUE_LAMBDA: return true;
        case TY_VALUE_OBJECT: return value->as.object != NULL;
        case TY_VALUE_EXT: return value->as.ext != NULL;
        case TY_VALUE_WRITER: return value->as.writer != NULL && !value->as.writer->failed;
        case TY_VALUE_TOKEN_RECORD: return true;
        case TY_VALUE_AST_RECORD: return value->as.dict.len != 0;
        case TY_VALUE_AST_BUILDER: return value->as.ast_builder != NULL;
    }
    return false;
}

TyValue ty_ast_builder_value(void) {
    TyValue value = ty_none();
    TyAstBuilder *builder = (TyAstBuilder *)calloc(1, sizeof(TyAstBuilder));
    if (!builder) return value;
    builder->refcount = 1;
    builder->lanes[0] = ty_list();
    builder->lanes[1] = ty_list();
    value.kind = TY_VALUE_AST_BUILDER;
    value.as.ast_builder = builder;
    return value;
}

static TyValue *ty_ast_builder_lane(TyValue *value, int64_t lane) {
    if (!value || value->kind != TY_VALUE_AST_BUILDER || !value->as.ast_builder ||
        lane < 0 || lane > 1) {
        return NULL;
    }
    return &value->as.ast_builder->lanes[(size_t)lane];
}

int64_t ty_ast_builder_len(const TyValue *value, int64_t lane) {
    TyValue *slot = ty_ast_builder_lane((TyValue *)value, lane);
    if (!slot || slot->kind != TY_VALUE_LIST || slot->as.list.len > INT64_MAX) return -1;
    return (int64_t)slot->as.list.len;
}

int ty_ast_builder_append(TyValue *value, int64_t lane, TyValue *item) {
    TyValue *slot = ty_ast_builder_lane(value, lane);
    if (!slot || !item) return -1;
    TyValue moved = ty_none();
    if (ty_value_move(&moved, item) != 0) return -1;
    if (ty_list_append(slot, moved) != 0) {
        ty_value_free(&moved);
        return -1;
    }
    return 0;
}

TyValue ty_ast_builder_get(const TyValue *value, int64_t lane, int64_t index) {
    TyValue *slot = ty_ast_builder_lane((TyValue *)value, lane);
    if (!slot || slot->kind != TY_VALUE_LIST || index < 0 ||
        (uint64_t)index >= slot->as.list.len) {
        return ty_none();
    }
    TyValue out = slot->as.list.items[(size_t)index];
    out.borrowed = true;
    return out;
}

TyValue ty_ast_builder_finish(TyValue *value) {
    if (!value || value->kind != TY_VALUE_AST_BUILDER || !value->as.ast_builder) {
        return ty_none();
    }
    TyAstBuilder *builder = value->as.ast_builder;
    if (builder->lanes[0].kind != TY_VALUE_LIST ||
        builder->lanes[1].kind != TY_VALUE_LIST) return ty_none();

    TyValue result = ty_list();
    result.as.list.items = (TyValue *)calloc(2, sizeof(TyValue));
    if (!result.as.list.items) return ty_none();
    result.as.list.len = 2;
    result.as.list.cap = 2;
    result.as.list.items[0] = builder->lanes[0];
    result.as.list.items[1] = builder->lanes[1];
    builder->lanes[0] = ty_list();
    builder->lanes[1] = ty_list();
    return result;
}

int64_t ty_ast_builder_token_count(const TyValue *value) {
    if (!value) return -1;
    if (value->kind == TY_VALUE_LIST) {
        return value->as.list.len <= INT64_MAX ? (int64_t)value->as.list.len : -1;
    }
    if (value->kind != TY_VALUE_AST_BUILDER || !value->as.ast_builder ||
        value->as.ast_builder->token_len > INT64_MAX) {
        return -1;
    }
    return (int64_t)value->as.ast_builder->token_len;
}

int ty_ast_builder_token_append(
    TyValue *value,
    const TyValue *kind,
    const TyValue *text,
    int64_t line,
    int64_t column
) {
    if (!value || value->kind != TY_VALUE_AST_BUILDER || !value->as.ast_builder ||
        !kind || !text) {
        return -1;
    }
    if (kind->kind != TY_VALUE_STRING || text->kind != TY_VALUE_STRING) return -1;
    TyString kind_text = ty_string_copy(kind->as.s.data, kind->as.s.len);
    TyString token_text = ty_string_copy(text->as.s.data, text->as.s.len);
    if (!kind_text.data || !token_text.data) {
        ty_string_free(&kind_text);
        ty_string_free(&token_text);
        return -1;
    }
    TyAstBuilder *builder = value->as.ast_builder;
    if (builder->token_len == builder->token_cap) {
        size_t next_cap = builder->token_cap ? builder->token_cap * 2u : 256u;
        if (next_cap < builder->token_cap ||
            next_cap > SIZE_MAX / sizeof(TyTokenRecordValue)) {
            ty_string_free(&kind_text);
            ty_string_free(&token_text);
            return -1;
        }
        TyTokenRecordValue *next = (TyTokenRecordValue *)realloc(
            builder->tokens,
            next_cap * sizeof(TyTokenRecordValue)
        );
        if (!next) {
            ty_string_free(&kind_text);
            ty_string_free(&token_text);
            return -1;
        }
        builder->tokens = next;
        builder->token_cap = next_cap;
    }
    TyTokenRecordValue *record = &builder->tokens[builder->token_len++];
    record->kind = kind_text;
    record->text = token_text;
    record->line = line;
    record->column = column;
    return 0;
}

TyValue ty_ast_builder_token_field(
    const TyValue *value,
    int64_t index,
    const char *field
) {
    if (!value || index < 0 || !field) return ty_none();
    if (value->kind == TY_VALUE_LIST) {
        if ((uint64_t)index >= value->as.list.len) return ty_none();
        const TyValue *item = &value->as.list.items[(size_t)index];
        if (item->kind == TY_VALUE_TOKEN_RECORD) {
            if (strcmp(field, "kind") == 0) {
                TyValue out = ty_string_value(item->as.token.kind);
                out.borrowed = true;
                return out;
            }
            if (strcmp(field, "text") == 0) {
                TyValue out = ty_string_value(item->as.token.text);
                out.borrowed = true;
                return out;
            }
            if (strcmp(field, "line") == 0) return ty_int(item->as.token.line);
            if (strcmp(field, "column") == 0) return ty_int(item->as.token.column);
            return ty_none();
        }
        if (item->kind == TY_VALUE_DICT || item->kind == TY_VALUE_AST_RECORD) {
            const TyValue *found = ty_dict_get_const(item, field);
            if (!found) return ty_none();
            TyValue out = *found;
            out.borrowed = true;
            return out;
        }
        return ty_none();
    }
    if (value->kind != TY_VALUE_AST_BUILDER || !value->as.ast_builder ||
        (uint64_t)index >= value->as.ast_builder->token_len) {
        return ty_none();
    }
    const TyTokenRecordValue *record =
        &value->as.ast_builder->tokens[(size_t)index];
    if (strcmp(field, "kind") == 0) {
        TyValue out = ty_string_value(record->kind);
        out.borrowed = true;
        return out;
    }
    if (strcmp(field, "text") == 0) {
        TyValue out = ty_string_value(record->text);
        out.borrowed = true;
        return out;
    }
    if (strcmp(field, "line") == 0) return ty_int(record->line);
    if (strcmp(field, "column") == 0) return ty_int(record->column);
    return ty_none();
}

int ty_list_append(TyValue *list, TyValue item) {
    if (!list || list->kind != TY_VALUE_LIST) return -1;
    if (ty_value_detach(&item) != 0) return -1;
    if (list->as.list.len == list->as.list.cap) {
        size_t next = list->as.list.cap == 0 ? 8 : list->as.list.cap * 2;
        TyValue *items = (TyValue *)realloc(list->as.list.items, next * sizeof(TyValue));
        if (!items) return -1;
        list->as.list.items = items;
        list->as.list.cap = next;
    }
    list->as.list.items[list->as.list.len++] = item;
    return 0;
}

int ty_list_remove_at(TyValue *list, size_t idx, TyValue *removed) {
    if (!list || list->kind != TY_VALUE_LIST || idx >= list->as.list.len) return -1;
    if (removed) *removed = list->as.list.items[idx];
    else ty_value_free(&list->as.list.items[idx]);
    for (size_t i = idx + 1; i < list->as.list.len; i++) {
        list->as.list.items[i - 1] = list->as.list.items[i];
    }
    list->as.list.len--;
    if (list->as.list.len < list->as.list.cap) list->as.list.items[list->as.list.len] = ty_none();
    return 0;
}

static bool ty_dict_find_index(const TyValue *dict, const char *key, size_t *out) {
    if (!dict || (dict->kind != TY_VALUE_DICT && dict->kind != TY_VALUE_AST_RECORD) || !key || !out) return false;
    size_t key_len = strlen(key);
    for (size_t i = 0; i < dict->as.dict.len; i++) {
        if (dict->as.dict.items[i].key.len == key_len && memcmp(dict->as.dict.items[i].key.data, key, key_len) == 0) {
            *out = i;
            return true;
        }
    }
    return false;
}

int ty_dict_set(TyValue *dict, const char *key, TyValue value) {
    if (!dict || (dict->kind != TY_VALUE_DICT && dict->kind != TY_VALUE_AST_RECORD) || !key) {
        ty_value_free(&value);
        return -1;
    }
    if (dict->kind == TY_VALUE_AST_RECORD) {
        if (strcmp(key, "kind") == 0) {
            if (value.kind != TY_VALUE_STRING || !value.as.s.data ||
                !ty_ast_kind_known(value.as.s.data, value.as.s.len)) {
                ty_value_free(&value);
                return -1;
            }
        } else if (!ty_ast_field_allowed(dict, key)) {
            ty_value_free(&value);
            return -1;
        }
    }
    if (ty_value_detach(&value) != 0) return -1;
    size_t idx = 0;
    if (ty_dict_find_index(dict, key, &idx)) {
        ty_value_free(dict->as.dict.items[idx].value);
        *dict->as.dict.items[idx].value = value;
        return 0;
    }
    if (dict->as.dict.len == dict->as.dict.cap) {
        size_t next = dict->as.dict.cap == 0 ? 8 : dict->as.dict.cap * 2;
        TyDictEntry *items = (TyDictEntry *)realloc(dict->as.dict.items, next * sizeof(TyDictEntry));
        if (!items) {
            ty_value_free(&value);
            return -1;
        }
        dict->as.dict.items = items;
        dict->as.dict.cap = next;
    }
    TyDictEntry *entry = &dict->as.dict.items[dict->as.dict.len++];
    entry->key = ty_string_from_cstr(key);
    entry->value = (TyValue *)malloc(sizeof(TyValue));
    if (!entry->key.data || !entry->value) {
        if (entry->key.data) ty_string_free(&entry->key);
        free(entry->value);
        dict->as.dict.len--;
        ty_value_free(&value);
        return -1;
    }
    *entry->value = value;
    return 0;
}

TyValue *ty_dict_get(TyValue *dict, const char *key) {
    size_t idx = 0;
    return ty_dict_find_index(dict, key, &idx) ? dict->as.dict.items[idx].value : NULL;
}

const TyValue *ty_dict_get_const(const TyValue *dict, const char *key) {
    size_t idx = 0;
    return ty_dict_find_index(dict, key, &idx) ? dict->as.dict.items[idx].value : NULL;
}

int ty_object_attr_set(TyValue *object, const char *name, TyValue value) {
    if (!object || object->kind != TY_VALUE_OBJECT || !object->as.object || !name) {
        ty_value_free(&value);
        return -1;
    }
    return ty_dict_set(&object->as.object->attrs, name, value);
}

TyValue *ty_object_attr_get(TyValue *object, const char *name) {
    if (!object || object->kind != TY_VALUE_OBJECT || !object->as.object || !name) return NULL;
    return ty_dict_get(&object->as.object->attrs, name);
}

const TyValue *ty_object_attr_get_const(const TyValue *object, const char *name) {
    if (!object || object->kind != TY_VALUE_OBJECT || !object->as.object || !name) return NULL;
    return ty_dict_get_const(&object->as.object->attrs, name);
}

void ty_env_init(TyEnv *env) {
    if (!env) return;
    memset(env, 0, sizeof(*env));
}

static bool ty_env_find_index(const TyEnv *env, const char *name, size_t *out) {
    if (!env || !name || !out) return false;
    size_t name_len = strlen(name);
    for (size_t i = 0; i < env->len; i++) {
        if (env->items[i].name.len == name_len && memcmp(env->items[i].name.data, name, name_len) == 0) {
            *out = i;
            return true;
        }
    }
    return false;
}

void ty_env_free(TyEnv *env) {
    if (!env) return;
    for (size_t i = 0; i < env->len; i++) {
        ty_string_free(&env->items[i].name);
        if (env->items[i].owns_value) ty_value_free(&env->items[i].value);
    }
    free(env->items);
    memset(env, 0, sizeof(*env));
}

int ty_env_set(TyEnv *env, const char *name, TyValue value) {
    if (!env || !name) {
        ty_value_free(&value);
        return -1;
    }
    if (value.borrowed) {
        TyValue detached = ty_value_clone(&value);
        if (value.kind != TY_VALUE_NONE && detached.kind == TY_VALUE_NONE) return -1;
        value = detached;
    }
    size_t idx = 0;
    if (ty_env_find_index(env, name, &idx)) {
        if (env->items[idx].owns_value) ty_value_free(&env->items[idx].value);
        env->items[idx].value = value;
        env->items[idx].owns_value = true;
        return 0;
    }
    if (env->len == env->cap) {
        size_t next = env->cap == 0 ? 32 : env->cap * 2;
        TyBinding *items = (TyBinding *)realloc(env->items, next * sizeof(TyBinding));
        if (!items) {
            ty_value_free(&value);
            return -1;
        }
        env->items = items;
        env->cap = next;
    }
    TyBinding *binding = &env->items[env->len++];
    binding->name = ty_string_from_cstr(name);
    if (!binding->name.data) {
        env->len--;
        ty_value_free(&value);
        return -1;
    }
    binding->value = value;
    binding->owns_value = true;
    return 0;
}

int ty_env_set_borrowed(TyEnv *env, const char *name, const TyValue *value) {
    if (!env || !name || !value) return -1;
    size_t idx = 0;
    if (ty_env_find_index(env, name, &idx)) {
        TyBinding *binding = &env->items[idx];
        if (binding->owns_value) ty_value_free(&binding->value);
        binding->value = *value;
        binding->value.borrowed = true;
        binding->owns_value = false;
        return 0;
    }
    if (env->len == env->cap) {
        size_t next = env->cap == 0 ? 32 : env->cap * 2;
        TyBinding *items = (TyBinding *)realloc(env->items, next * sizeof(TyBinding));
        if (!items) return -1;
        env->items = items;
        env->cap = next;
    }
    TyBinding *binding = &env->items[env->len++];
    binding->name = ty_string_from_cstr(name);
    if (!binding->name.data) {
        env->len--;
        return -1;
    }
    binding->value = *value;
    binding->value.borrowed = true;
    binding->owns_value = false;
    return 0;
}

TyValue *ty_env_get(TyEnv *env, const char *name) {
    size_t idx = 0;
    if (!ty_env_find_index(env, name, &idx)) return NULL;
    TyBinding *binding = &env->items[idx];
    if (!binding->owns_value) {
        TyValue detached = ty_value_clone(&binding->value);
        if (binding->value.kind != TY_VALUE_NONE && detached.kind == TY_VALUE_NONE) return NULL;
        binding->value = detached;
        binding->owns_value = true;
    }
    return &binding->value;
}

const TyValue *ty_env_get_const(const TyEnv *env, const char *name) {
    size_t idx = 0;
    return ty_env_find_index(env, name, &idx) ? &env->items[idx].value : NULL;
}

void ty_frame_init(TyFrame *frame, TyEnv *globals) {
    if (!frame) return;
    ty_env_init(&frame->locals);
    frame->globals = globals;
}

void ty_frame_free(TyFrame *frame) {
    if (!frame) return;
    ty_env_free(&frame->locals);
    frame->globals = NULL;
}

int ty_frame_set_local(TyFrame *frame, const char *name, TyValue value) {
    if (!frame) {
        ty_value_free(&value);
        return -1;
    }
    return ty_env_set(&frame->locals, name, value);
}

int ty_frame_set_local_borrowed(TyFrame *frame, const char *name, const TyValue *value) {
    if (!frame) return -1;
    return ty_env_set_borrowed(&frame->locals, name, value);
}

int ty_frame_set_global(TyFrame *frame, const char *name, TyValue value) {
    if (!frame || !frame->globals) {
        ty_value_free(&value);
        return -1;
    }
    return ty_env_set(frame->globals, name, value);
}

TyValue *ty_frame_lookup(TyFrame *frame, const char *name) {
    if (!frame) return NULL;
    TyValue *local = ty_env_get(&frame->locals, name);
    if (local) return local;
    return frame->globals ? ty_env_get(frame->globals, name) : NULL;
}

const TyValue *ty_frame_lookup_const(const TyFrame *frame, const char *name) {
    if (!frame) return NULL;
    const TyValue *local = ty_env_get_const(&frame->locals, name);
    if (local) return local;
    return frame->globals ? ty_env_get_const(frame->globals, name) : NULL;
}

int ty_runtime_selftest(void) {
    TyEnv globals;
    ty_env_init(&globals);
    TyFrame frame;
    ty_frame_init(&frame, &globals);
    int ok = 1;

    if (ty_frame_set_global(&frame, "shared", ty_int(41)) != 0) ok = 0;
    const TyValue *shared = ty_frame_lookup_const(&frame, "shared");
    if (!shared || shared->kind != TY_VALUE_INT || shared->as.i != 41) ok = 0;

    if (ty_frame_set_local(&frame, "shared", ty_int(7)) != 0) ok = 0;
    const TyValue *shadow = ty_frame_lookup_const(&frame, "shared");
    if (!shadow || shadow->kind != TY_VALUE_INT || shadow->as.i != 7) ok = 0;
    const TyValue *global_shared = ty_env_get_const(&globals, "shared");
    if (!global_shared || global_shared->kind != TY_VALUE_INT || global_shared->as.i != 41) ok = 0;

    TyValue list = ty_list();
    if (ty_list_append(&list, ty_string_value(ty_string_from_cstr("a"))) != 0) ok = 0;
    if (ty_frame_set_local(&frame, "items", list) != 0) ok = 0;
    const TyValue *items = ty_frame_lookup_const(&frame, "items");
    if (!items || items->kind != TY_VALUE_LIST || items->as.list.len != 1) ok = 0;

    TyValue copy = ty_value_clone(items);
    if (copy.kind != TY_VALUE_LIST || copy.as.list.len != 1) ok = 0;
    ty_value_free(&copy);

    TyValue owned_source = ty_string_value(ty_string_from_cstr("owned"));
    TyValue owned_copy;
    TyValue owned_move;
    ty_value_init(&owned_copy);
    ty_value_init(&owned_move);
    if (ty_value_copy(&owned_copy, &owned_source) != 0 ||
        owned_copy.kind != TY_VALUE_STRING || owned_copy.as.s.len != 5) ok = 0;
    if (ty_value_move(&owned_move, &owned_source) != 0 ||
        owned_source.kind != TY_VALUE_NONE || owned_move.kind != TY_VALUE_STRING ||
        owned_move.as.s.len != 5) ok = 0;
    ty_value_release(&owned_copy);
    ty_value_release(&owned_move);

    const char *writer_path = "/tmp/tyrionc_writer_selftest.txt";
    TyValue writer = ty_writer_open(ty_string_from_cstr(writer_path));
    TyValue writer_copy = ty_value_clone(&writer);
    TyString writer_text = ty_string_from_cstr("streamed");
    if (writer.kind != TY_VALUE_WRITER || writer_copy.kind != TY_VALUE_WRITER) ok = 0;
    if (ty_writer_set_x86_backend(&writer, true) != 0 ||
        !ty_writer_is_x86_backend(&writer_copy)) ok = 0;
    if (ty_writer_append(&writer_copy, writer_text) != 0) ok = 0;
    if (ty_writer_bytes(&writer) != 8 || ty_writer_close(&writer) != 0 || ty_writer_failed(&writer_copy)) ok = 0;
    ty_string_free(&writer_text);
    ty_value_free(&writer_copy);
    ty_value_free(&writer);
    FILE *writer_check = fopen(writer_path, "rb");
    char writer_buf[16] = {0};
    if (!writer_check || fread(writer_buf, 1, 8, writer_check) != 8 || memcmp(writer_buf, "streamed", 8) != 0) ok = 0;
    if (writer_check) fclose(writer_check);
    remove(writer_path);

    TyValue builder = ty_ast_builder_value();
    TyValue builder_alias = ty_value_clone(&builder);
    TyValue token = ty_dict();
    TyValue record = ty_dict();
    if (builder.kind != TY_VALUE_AST_BUILDER || builder_alias.kind != TY_VALUE_AST_BUILDER ||
        ty_dict_set(&token, "text", ty_string_value(ty_string_from_cstr("builder"))) != 0 ||
        ty_dict_set(&record, "field0", ty_int(17)) != 0 ||
        ty_ast_builder_append(&builder, 0, &token) != 0 ||
        ty_ast_builder_append(&builder_alias, 1, &record) != 0 ||
        token.kind != TY_VALUE_NONE || record.kind != TY_VALUE_NONE ||
        ty_ast_builder_len(&builder, 0) != 1 ||
        ty_ast_builder_len(&builder_alias, 1) != 1) {
        ok = 0;
    }
    TyValue token_copy = ty_ast_builder_get(&builder_alias, 0, 0);
    const TyValue *token_text = ty_dict_get_const(&token_copy, "text");
    if (!token_copy.borrowed || !token_text || token_text->kind != TY_VALUE_STRING ||
        token_text->as.s.len != 7 || memcmp(token_text->as.s.data, "builder", 7) != 0) {
        ok = 0;
    }
    TyValue compact_kind = ty_string_value(ty_string_from_cstr("IDENTIFIER"));
    TyValue compact_text = ty_string_value(ty_string_from_cstr("alpha"));
    if (ty_ast_builder_token_append(&builder, &compact_kind, &compact_text, 3, 7) != 0 ||
        ty_ast_builder_token_count(&builder_alias) != 1) {
        ok = 0;
    }
    TyValue compact_kind_field = ty_ast_builder_token_field(&builder_alias, 0, "kind");
    TyValue compact_text_field = ty_ast_builder_token_field(&builder_alias, 0, "text");
    TyValue compact_line_field = ty_ast_builder_token_field(&builder_alias, 0, "line");
    TyValue compact_column_field = ty_ast_builder_token_field(&builder_alias, 0, "column");
    if (compact_kind_field.kind != TY_VALUE_STRING ||
        compact_kind_field.as.s.len != 10 ||
        memcmp(compact_kind_field.as.s.data, "IDENTIFIER", 10) != 0 ||
        compact_text_field.kind != TY_VALUE_STRING ||
        compact_text_field.as.s.len != 5 ||
        memcmp(compact_text_field.as.s.data, "alpha", 5) != 0 ||
        compact_line_field.kind != TY_VALUE_INT || compact_line_field.as.i != 3 ||
        compact_column_field.kind != TY_VALUE_INT || compact_column_field.as.i != 7) {
        ok = 0;
    }
    ty_value_free(&compact_kind_field);
    ty_value_free(&compact_text_field);
    ty_value_free(&compact_line_field);
    ty_value_free(&compact_column_field);
    ty_value_free(&compact_kind);
    ty_value_free(&compact_text);
    TyValue *builder_lane0 = ty_ast_builder_lane(&builder, 0);
    TyValue *builder_lane1 = ty_ast_builder_lane(&builder, 1);
    TyValue *lane0_items = builder_lane0 ? builder_lane0->as.list.items : NULL;
    TyValue *lane1_items = builder_lane1 ? builder_lane1->as.list.items : NULL;
    TyValue builder_result = ty_ast_builder_finish(&builder);
    if (builder_result.kind != TY_VALUE_LIST || builder_result.as.list.len != 2 ||
        builder_result.as.list.items[0].kind != TY_VALUE_LIST ||
        builder_result.as.list.items[0].as.list.len != 1 ||
        builder_result.as.list.items[0].as.list.items != lane0_items ||
        builder_result.as.list.items[1].kind != TY_VALUE_LIST ||
        builder_result.as.list.items[1].as.list.len != 1 ||
        builder_result.as.list.items[1].as.list.items != lane1_items ||
        ty_ast_builder_len(&builder_alias, 0) != 0 ||
        ty_ast_builder_len(&builder_alias, 1) != 0) {
        ok = 0;
    }
    ty_value_free(&builder_result);
    ty_value_free(&token_copy);
    ty_value_free(&token);
    ty_value_free(&record);
    ty_value_free(&builder_alias);
    ty_value_free(&builder);

    ty_frame_free(&frame);
    ty_env_free(&globals);
    return ok ? 0 : 1;
}
