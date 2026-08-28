/*
 * Tyrion Bootstrap Compiler
 * (c) 2026 Dennis Vink — https://drvink.com/
 * Project: https://github.com/dennisvink/
 * SPDX-License-Identifier: MIT
 */

#include "tyrionc.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *skip_spaces(const char *p, const char *end) {
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) p++;
    return p;
}

static bool starts_with_span(const char *p, const char *end, const char *prefix) {
    size_t n = strlen(prefix);
    return (size_t)(end - p) >= n && memcmp(p, prefix, n) == 0;
}

static bool span_contains(const char *p, const char *end, const char *needle) {
    size_t n = strlen(needle);
    if (n == 0 || (size_t)(end - p) < n) return false;
    for (const char *cur = p; cur + n <= end; cur++) {
        if (memcmp(cur, needle, n) == 0) return true;
    }
    return false;
}

static bool top_level_def_name_is(const char *p, const char *end, const char *name) {
    const char *cur = skip_spaces(p, end);
    if (cur != p) return false;
    if (!starts_with_span(cur, end, "def ")) return false;
    cur += 4;
    size_t n = strlen(name);
    if ((size_t)(end - cur) < n + 1u) return false;
    return memcmp(cur, name, n) == 0 && cur[n] == '(';
}

TySourceInventory ty_source_inventory(const TySource *source) {
    TySourceInventory inv;
    memset(&inv, 0, sizeof(inv));
    if (!source || !source->text) return inv;

    const char *end = source->text + source->len;
    const char *line = source->text;
    while (line < end) {
        const char *line_end = line;
        while (line_end < end && *line_end != '\n') line_end++;
        inv.line_count++;
        const char *trimmed = skip_spaces(line, line_end);
        if (trimmed < line_end && *trimmed != '#') inv.nonempty_line_count++;
        if (starts_with_span(line, line_end, "def ")) inv.top_level_function_count++;
        if (top_level_def_name_is(line, line_end, "cli_main")) inv.has_cli_main = true;
        if (top_level_def_name_is(line, line_end, "selfhost_native_build")) inv.has_selfhost_native_build = true;
        if (span_contains(line, line_end, "__tyrion_")) inv.native_helper_reference_count++;
        if (span_contains(line, line_end, "__tyrion_native_link")) inv.native_link_reference_count++;
        if (span_contains(line, line_end, "__tyrion_native_host_")) inv.host_extension_reference_count++;
        line = line_end < end ? line_end + 1 : end;
    }
    return inv;
}

void ty_source_inventory_print(const TySourceInventory *inventory, const char *path) {
    if (!inventory) return;
    printf("source=%s\n", path ? path : "<unknown>");
    printf("line_count=%zu\n", inventory->line_count);
    printf("nonempty_line_count=%zu\n", inventory->nonempty_line_count);
    printf("top_level_function_count=%zu\n", inventory->top_level_function_count);
    printf("native_helper_reference_count=%zu\n", inventory->native_helper_reference_count);
    printf("native_link_reference_count=%zu\n", inventory->native_link_reference_count);
    printf("host_extension_reference_count=%zu\n", inventory->host_extension_reference_count);
    printf("has_cli_main=%d\n", inventory->has_cli_main ? 1 : 0);
    printf("has_selfhost_native_build=%d\n", inventory->has_selfhost_native_build ? 1 : 0);
}

static int function_push(TyProgram *program, TyFunction function) {
    if (program->function_count == program->function_cap) {
        size_t next = program->function_cap == 0 ? 128 : program->function_cap * 2;
        TyFunction *items = (TyFunction *)realloc(program->functions, next * sizeof(TyFunction));
        if (!items) return -1;
        program->functions = items;
        program->function_cap = next;
    }
    program->functions[program->function_count++] = function;
    return 0;
}

static uint64_t function_name_hash(const char *data, size_t len) {
    uint64_t hash = UINT64_C(1469598103934665603);
    for (size_t i = 0; i < len; i++) {
        hash ^= (unsigned char)data[i];
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

static int function_index_build(TyProgram *program) {
    if (!program || program->function_count == 0) return 0;
    size_t capacity = 8;
    while (capacity < program->function_count * 2) {
        if (capacity > SIZE_MAX / 2) return -1;
        capacity *= 2;
    }
    TyFunctionIndexEntry *entries = (TyFunctionIndexEntry *)calloc(capacity, sizeof(TyFunctionIndexEntry));
    if (!entries) return -1;
    for (size_t i = 0; i < program->function_count; i++) {
        const TyFunction *function = &program->functions[i];
        uint64_t hash = function_name_hash(function->name.data, function->name.len);
        size_t slot = (size_t)hash & (capacity - 1);
        for (;;) {
            TyFunctionIndexEntry *entry = &entries[slot];
            if (!entry->occupied) {
                entry->occupied = true;
                entry->hash = hash;
                entry->function_index = i;
                break;
            }
            const TyFunction *existing = &program->functions[entry->function_index];
            if (entry->hash == hash && existing->name.len == function->name.len &&
                memcmp(existing->name.data, function->name.data, function->name.len) == 0) {
                break;
            }
            slot = (slot + 1) & (capacity - 1);
        }
    }
    program->function_index = entries;
    program->function_index_capacity = capacity;
    return 0;
}

static int class_push(TyProgram *program, TyClass klass) {
    if (program->class_count == program->class_cap) {
        size_t next = program->class_cap == 0 ? 16 : program->class_cap * 2;
        TyClass *items = (TyClass *)realloc(program->classes, next * sizeof(TyClass));
        if (!items) return -1;
        program->classes = items;
        program->class_cap = next;
    }
    program->classes[program->class_count++] = klass;
    return 0;
}

static int param_push(TyFunction *function, TyParam param) {
    if (function->param_count == function->param_cap) {
        size_t next = function->param_cap == 0 ? 4 : function->param_cap * 2;
        TyParam *items = (TyParam *)realloc(function->params, next * sizeof(TyParam));
        if (!items) return -1;
        function->params = items;
        function->param_cap = next;
    }
    function->params[function->param_count++] = param;
    return 0;
}

static bool is_trivia(TyTokenKind kind) {
    return kind == TY_TOKEN_NEWLINE || kind == TY_TOKEN_INDENT || kind == TY_TOKEN_DEDENT;
}

static bool is_expr_stop(TyTokenKind kind) {
    return kind == TY_TOKEN_NEWLINE || kind == TY_TOKEN_INDENT || kind == TY_TOKEN_DEDENT || kind == TY_TOKEN_EOF;
}

static size_t skip_to_next_statement(const TyTokenList *tokens, size_t i) {
    while (i < tokens->len && tokens->items[i].kind != TY_TOKEN_NEWLINE && tokens->items[i].kind != TY_TOKEN_EOF) i++;
    while (i < tokens->len && tokens->items[i].kind == TY_TOKEN_NEWLINE) i++;
    return i;
}

typedef struct AstParser {
    const TyTokenList *tokens;
    size_t pos;
    size_t end;
} AstParser;

static bool is_cmp_operator(TyTokenKind kind);

static TyExpr *expr_new(TyExprKind kind) {
    TyExpr *expr = (TyExpr *)calloc(1, sizeof(TyExpr));
    if (expr) expr->kind = kind;
    return expr;
}

static int expr_child_push(TyExpr *expr, TyExpr *child) {
    if (!expr || !child) return -1;
    if (expr->children.len == expr->children.cap) {
        size_t next = expr->children.cap == 0 ? 4 : expr->children.cap * 2;
        TyExpr **items = (TyExpr **)realloc(expr->children.items, next * sizeof(TyExpr *));
        if (!items) return -1;
        expr->children.items = items;
        expr->children.cap = next;
    }
    expr->children.items[expr->children.len++] = child;
    return 0;
}

void ty_expr_free(TyExpr *expr) {
    if (!expr) return;
    ty_string_free(&expr->text);
    ty_expr_free(expr->left);
    ty_expr_free(expr->right);
    for (size_t i = 0; i < expr->children.len; i++) ty_expr_free(expr->children.items[i]);
    free(expr->children.items);
    free(expr);
}

static TyTokenKind ast_peek(const AstParser *parser) {
    if (parser->pos >= parser->end || parser->pos >= parser->tokens->len) return TY_TOKEN_EOF;
    return parser->tokens->items[parser->pos].kind;
}

static bool ast_match(AstParser *parser, TyTokenKind kind) {
    if (ast_peek(parser) != kind) return false;
    parser->pos++;
    return true;
}

static TyString token_text_copy(const TyToken *token) {
    return ty_string_copy(token->lexeme ? token->lexeme : "", token->len);
}

static bool token_text_is(const TyToken *token, const char *text) {
    size_t len = strlen(text);
    return token && token->lexeme && token->len == len && memcmp(token->lexeme, text, len) == 0;
}

static TyString token_string_literal_copy(const TyToken *token) {
    if (!token || token->len < 2) return ty_string_copy("", 0);
    const char *start = token->lexeme + 1;
    size_t len = token->len - 2;
    char *buf = (char *)malloc(len + 1u);
    if (!buf) return ty_string_copy("", 0);
    size_t out = 0;
    for (size_t i = 0; i < len; i++) {
        char ch = start[i];
        if (ch == '\\' && i + 1 < len) {
            char esc = start[++i];
            if (esc == 'n') ch = '\n';
            else if (esc == 't') ch = '\t';
            else if (esc == 'r') ch = '\r';
            else ch = esc;
        }
        buf[out++] = ch;
    }
    buf[out] = '\0';
    TyString s;
    s.data = buf;
    s.len = out;
    return s;
}

static int64_t token_int_value(const TyToken *token) {
    char buf[64];
    size_t n = token->len < sizeof(buf) - 1 ? token->len : sizeof(buf) - 1;
    size_t out = 0;
    for (size_t i = 0; i < n; i++) {
        if (token->lexeme[i] != '_') buf[out++] = token->lexeme[i];
    }
    buf[out] = '\0';
    return strtoll(buf, NULL, 10);
}

static double token_float_value(const TyToken *token) {
    char buf[128];
    size_t n = token->len < sizeof(buf) - 1 ? token->len : sizeof(buf) - 1;
    size_t out = 0;
    for (size_t i = 0; i < n; i++) {
        if (token->lexeme[i] != '_') buf[out++] = token->lexeme[i];
    }
    buf[out] = '\0';
    return strtod(buf, NULL);
}

static int ast_parse_or(AstParser *parser, TyExpr **out);

static int ast_parse_call_arg(AstParser *parser, TyExpr **out) {
    if (ast_match(parser, TY_TOKEN_STAR)) {
        TyExpr *value = NULL;
        if (ast_parse_or(parser, &value) != 0) return -1;
        TyExpr *starred = expr_new(TY_EXPR_STARRED);
        if (!starred) {
            ty_expr_free(value);
            return -1;
        }
        starred->left = value;
        *out = starred;
        return 0;
    }
    if (ast_peek(parser) == TY_TOKEN_IDENTIFIER &&
        parser->pos + 1 < parser->end &&
        parser->tokens->items[parser->pos + 1].kind == TY_TOKEN_EQ) {
        const TyToken *name = &parser->tokens->items[parser->pos];
        parser->pos += 2;
        TyExpr *value = NULL;
        if (ast_parse_or(parser, &value) != 0) return -1;
        TyExpr *kw = expr_new(TY_EXPR_KWARG);
        if (!kw) {
            ty_expr_free(value);
            return -1;
        }
        kw->text = token_text_copy(name);
        kw->left = value;
        *out = kw;
        return 0;
    }
    return ast_parse_or(parser, out);
}

static int ast_parse_primary(AstParser *parser, TyExpr **out) {
    TyTokenKind kind = ast_peek(parser);
    const TyToken *token = parser->pos < parser->tokens->len ? &parser->tokens->items[parser->pos] : NULL;
    if (kind == TY_TOKEN_INT) {
        TyExpr *expr = expr_new(TY_EXPR_INT);
        if (!expr) return -1;
        expr->int_value = token_int_value(token);
        parser->pos++;
        *out = expr;
        return 0;
    }
    if (kind == TY_TOKEN_FLOAT) {
        TyExpr *expr = expr_new(TY_EXPR_FLOAT);
        if (!expr) return -1;
        expr->float_value = token_float_value(token);
        parser->pos++;
        *out = expr;
        return 0;
    }
    if (kind == TY_TOKEN_STRING) {
        TyExpr *expr = expr_new(TY_EXPR_STRING);
        if (!expr) return -1;
        expr->text = token_string_literal_copy(token);
        parser->pos++;
        *out = expr;
        return 0;
    }
    if (kind == TY_TOKEN_KW_TRUE || kind == TY_TOKEN_KW_FALSE) {
        TyExpr *expr = expr_new(TY_EXPR_BOOL);
        if (!expr) return -1;
        expr->bool_value = kind == TY_TOKEN_KW_TRUE;
        parser->pos++;
        *out = expr;
        return 0;
    }
    if (kind == TY_TOKEN_KW_NONE) {
        TyExpr *expr = expr_new(TY_EXPR_NONE);
        if (!expr) return -1;
        parser->pos++;
        *out = expr;
        return 0;
    }
    if (kind == TY_TOKEN_KW_LAMBDA || (kind == TY_TOKEN_IDENTIFIER && token_text_is(token, "lambda"))) {
        parser->pos++;
        if (ast_peek(parser) != TY_TOKEN_IDENTIFIER) return -1;
        const TyToken *param = &parser->tokens->items[parser->pos++];
        if (!ast_match(parser, TY_TOKEN_COLON)) return -1;
        TyExpr *body = NULL;
        if (ast_parse_or(parser, &body) != 0) return -1;
        TyExpr *expr = expr_new(TY_EXPR_LAMBDA);
        if (!expr) {
            ty_expr_free(body);
            return -1;
        }
        expr->text = token_text_copy(param);
        expr->left = body;
        *out = expr;
        return 0;
    }
    if (kind == TY_TOKEN_IDENTIFIER) {
        TyExpr *expr = expr_new(TY_EXPR_VAR);
        if (!expr) return -1;
        expr->text = token_text_copy(token);
        parser->pos++;
        *out = expr;
        return 0;
    }
    if (ast_match(parser, TY_TOKEN_LPAREN)) {
        if (ast_peek(parser) == TY_TOKEN_RPAREN) {
            parser->pos++;
            TyExpr *expr = expr_new(TY_EXPR_TUPLE);
            if (!expr) return -1;
            *out = expr;
            return 0;
        }
        TyExpr *first = NULL;
        if (ast_parse_or(parser, &first) != 0) return -1;
        if (ast_match(parser, TY_TOKEN_COMMA)) {
            TyExpr *expr = expr_new(TY_EXPR_TUPLE);
            if (!expr || expr_child_push(expr, first) != 0) {
                ty_expr_free(first);
                ty_expr_free(expr);
                return -1;
            }
            first = NULL;
            while (ast_peek(parser) != TY_TOKEN_RPAREN) {
                TyExpr *item = NULL;
                if (ast_parse_or(parser, &item) != 0 || expr_child_push(expr, item) != 0) {
                    ty_expr_free(item);
                    ty_expr_free(expr);
                    return -1;
                }
                if (!ast_match(parser, TY_TOKEN_COMMA)) break;
            }
            if (!ast_match(parser, TY_TOKEN_RPAREN)) {
                ty_expr_free(expr);
                return -1;
            }
            *out = expr;
            return 0;
        }
        if (!ast_match(parser, TY_TOKEN_RPAREN)) {
            ty_expr_free(first);
            return -1;
        }
        *out = first;
        return 0;
    }
    if (ast_match(parser, TY_TOKEN_LBRACKET)) {
        TyExpr *expr = expr_new(TY_EXPR_LIST);
        if (!expr) return -1;
        if (ast_peek(parser) != TY_TOKEN_RBRACKET) {
            TyExpr *item = NULL;
            if (ast_parse_or(parser, &item) != 0) {
                ty_expr_free(expr);
                return -1;
            }
            if (ast_match(parser, TY_TOKEN_KW_FOR)) {
                if (ast_peek(parser) != TY_TOKEN_IDENTIFIER) {
                    ty_expr_free(item);
                    ty_expr_free(expr);
                    return -1;
                }
                const TyToken *var = &parser->tokens->items[parser->pos++];
                if (!ast_match(parser, TY_TOKEN_KW_IN)) {
                    ty_expr_free(item);
                    ty_expr_free(expr);
                    return -1;
                }
                TyExpr *iterable = NULL;
                if (ast_parse_or(parser, &iterable) != 0) {
                    ty_expr_free(item);
                    ty_expr_free(expr);
                    return -1;
                }
                expr->kind = TY_EXPR_LIST_COMP;
                expr->text = token_text_copy(var);
                expr->left = item;
                expr->right = iterable;
                item = NULL;
                iterable = NULL;
                if (ast_match(parser, TY_TOKEN_KW_IF)) {
                    TyExpr *cond = NULL;
                    if (ast_parse_or(parser, &cond) != 0 || expr_child_push(expr, cond) != 0) {
                        ty_expr_free(cond);
                        ty_expr_free(expr);
                        return -1;
                    }
                }
            } else {
                if (expr_child_push(expr, item) != 0) {
                    ty_expr_free(item);
                    ty_expr_free(expr);
                    return -1;
                }
                item = NULL;
                while (ast_match(parser, TY_TOKEN_COMMA) && ast_peek(parser) != TY_TOKEN_RBRACKET) {
                    TyExpr *next = NULL;
                    if (ast_parse_or(parser, &next) != 0 || expr_child_push(expr, next) != 0) {
                        ty_expr_free(next);
                        ty_expr_free(expr);
                        return -1;
                    }
                }
            }
        }
        if (!ast_match(parser, TY_TOKEN_RBRACKET)) {
            ty_expr_free(expr);
            return -1;
        }
        *out = expr;
        return 0;
    }
    if (ast_match(parser, TY_TOKEN_LBRACE)) {
        TyExpr *expr = expr_new(TY_EXPR_DICT);
        if (!expr) return -1;
        if (ast_peek(parser) != TY_TOKEN_RBRACE) {
            while (true) {
                TyExpr *key = NULL;
                TyExpr *value = NULL;
                if (ast_parse_or(parser, &key) != 0) {
                    ty_expr_free(expr);
                    return -1;
                }
                if (!ast_match(parser, TY_TOKEN_COLON)) {
                    expr->kind = TY_EXPR_SET;
                    if (expr_child_push(expr, key) != 0) {
                        ty_expr_free(key);
                        ty_expr_free(expr);
                        return -1;
                    }
                    key = NULL;
                    while (ast_match(parser, TY_TOKEN_COMMA) && ast_peek(parser) != TY_TOKEN_RBRACE) {
                        TyExpr *item = NULL;
                        if (ast_parse_or(parser, &item) != 0 || expr_child_push(expr, item) != 0) {
                            ty_expr_free(item);
                            ty_expr_free(expr);
                            return -1;
                        }
                    }
                    if (!ast_match(parser, TY_TOKEN_RBRACE)) {
                        ty_expr_free(expr);
                        return -1;
                    }
                    *out = expr;
                    return 0;
                }
                if (ast_parse_or(parser, &value) != 0) {
                    ty_expr_free(key);
                    ty_expr_free(value);
                    ty_expr_free(expr);
                    return -1;
                }
                if (ast_match(parser, TY_TOKEN_KW_FOR)) {
                    if (ast_peek(parser) != TY_TOKEN_IDENTIFIER) {
                        ty_expr_free(key);
                        ty_expr_free(value);
                        ty_expr_free(expr);
                        return -1;
                    }
                    const TyToken *var = &parser->tokens->items[parser->pos++];
                    if (!ast_match(parser, TY_TOKEN_KW_IN)) {
                        ty_expr_free(key);
                        ty_expr_free(value);
                        ty_expr_free(expr);
                        return -1;
                    }
                    TyExpr *iterable = NULL;
                    if (ast_parse_or(parser, &iterable) != 0) {
                        ty_expr_free(key);
                        ty_expr_free(value);
                        ty_expr_free(expr);
                        return -1;
                    }
                    expr->kind = TY_EXPR_DICT_COMP;
                    expr->text = token_text_copy(var);
                    expr->left = key;
                    expr->right = value;
                    if (expr_child_push(expr, iterable) != 0) {
                        ty_expr_free(iterable);
                        ty_expr_free(expr);
                        return -1;
                    }
                    key = NULL;
                    value = NULL;
                    if (ast_match(parser, TY_TOKEN_KW_IF)) {
                        TyExpr *cond = NULL;
                        if (ast_parse_or(parser, &cond) != 0 || expr_child_push(expr, cond) != 0) {
                            ty_expr_free(cond);
                            ty_expr_free(expr);
                            return -1;
                        }
                    }
                    if (!ast_match(parser, TY_TOKEN_RBRACE)) {
                        ty_expr_free(expr);
                        return -1;
                    }
                    *out = expr;
                    return 0;
                }
                if (expr_child_push(expr, key) != 0) {
                    ty_expr_free(key);
                    ty_expr_free(value);
                    ty_expr_free(expr);
                    return -1;
                }
                key = NULL;
                if (expr_child_push(expr, value) != 0) {
                    ty_expr_free(value);
                    ty_expr_free(expr);
                    return -1;
                }
                value = NULL;
                if (!ast_match(parser, TY_TOKEN_COMMA)) break;
                if (ast_peek(parser) == TY_TOKEN_RBRACE) break;
            }
        }
        if (!ast_match(parser, TY_TOKEN_RBRACE)) {
            ty_expr_free(expr);
            return -1;
        }
        *out = expr;
        return 0;
    }
    return -1;
}

static int ast_parse_postfix(AstParser *parser, TyExpr **out) {
    if (ast_parse_primary(parser, out) != 0) return -1;
    while (true) {
        if (ast_match(parser, TY_TOKEN_LPAREN)) {
            TyExpr *call = expr_new(TY_EXPR_CALL);
            if (!call) return -1;
            call->left = *out;
            *out = NULL;
            if (ast_peek(parser) != TY_TOKEN_RPAREN) {
                while (true) {
                    TyExpr *arg = NULL;
                    if (ast_parse_call_arg(parser, &arg) != 0 || expr_child_push(call, arg) != 0) {
                        ty_expr_free(arg);
                        ty_expr_free(call);
                        return -1;
                    }
                    if (!ast_match(parser, TY_TOKEN_COMMA)) break;
                    if (ast_peek(parser) == TY_TOKEN_RPAREN) break;
                }
            }
            if (!ast_match(parser, TY_TOKEN_RPAREN)) {
                ty_expr_free(call);
                return -1;
            }
            if (call->text.data && call->text.len == 6 && memcmp(call->text.data, "update", 6) == 0) {
                TyExpr *helper = expr_new(TY_EXPR_CALL);
                TyExpr *callee = expr_new(TY_EXPR_VAR);
                TyExpr *other = expr_new(TY_EXPR_NONE);
                TyExpr *keywords = expr_new(TY_EXPR_DICT);
                if (!helper || !callee || !other || !keywords) {
                    ty_expr_free(helper); ty_expr_free(callee); ty_expr_free(other); ty_expr_free(keywords); ty_expr_free(call); return -1;
                }
                callee->text = ty_string_from_cstr("__tyrion_method_dict_update");
                helper->left = callee;
                if (expr_child_push(helper, call->left) != 0) { call->left = NULL; ty_expr_free(helper); ty_expr_free(other); ty_expr_free(keywords); ty_expr_free(call); return -1; }
                call->left = NULL;
                for (size_t i = 0; i < call->children.len; i++) {
                    TyExpr *arg = call->children.items[i];
                    if (arg->kind == TY_EXPR_KWARG) {
                        TyExpr *key = expr_new(TY_EXPR_STRING);
                        if (!key || expr_child_push(keywords, key) != 0 || expr_child_push(keywords, arg->left) != 0) { ty_expr_free(key); ty_expr_free(helper); ty_expr_free(other); ty_expr_free(keywords); ty_expr_free(call); return -1; }
                        key->text = ty_string_copy(arg->text.data, arg->text.len);
                        arg->left = NULL;
                    } else if (other->kind == TY_EXPR_NONE) {
                        ty_expr_free(other); other = arg;
                    } else {
                        ty_expr_free(arg);
                    }
                }
                if (expr_child_push(helper, other) != 0 || expr_child_push(helper, keywords) != 0) { ty_expr_free(helper); ty_expr_free(call); return -1; }
                free(call->children.items);
                call->children.items = NULL;
                call->children.len = 0;
                call->children.cap = 0;
                ty_expr_free(call);
                *out = helper;
                continue;
            }
            *out = call;
            continue;
        }
        if (ast_match(parser, TY_TOKEN_DOT)) {
            if (ast_peek(parser) != TY_TOKEN_IDENTIFIER) return -1;
            const TyToken *name = &parser->tokens->items[parser->pos++];
            if (!ast_match(parser, TY_TOKEN_LPAREN)) {
                TyExpr *attr = expr_new(TY_EXPR_ATTR);
                if (!attr) return -1;
                attr->left = *out;
                *out = NULL;
                attr->text = token_text_copy(name);
                *out = attr;
                continue;
            }
            TyExpr *call = expr_new(TY_EXPR_METHOD_CALL);
            if (!call) return -1;
            call->left = *out;
            *out = NULL;
            call->text = token_text_copy(name);
            if (ast_peek(parser) != TY_TOKEN_RPAREN) {
                while (true) {
                    TyExpr *arg = NULL;
                    if (ast_parse_call_arg(parser, &arg) != 0 || expr_child_push(call, arg) != 0) {
                        ty_expr_free(arg);
                        ty_expr_free(call);
                        return -1;
                    }
                    if (!ast_match(parser, TY_TOKEN_COMMA)) break;
                    if (ast_peek(parser) == TY_TOKEN_RPAREN) break;
                }
            }
            if (!ast_match(parser, TY_TOKEN_RPAREN)) {
                ty_expr_free(call);
                return -1;
            }
            if (call->text.data && call->text.len == 8 && memcmp(call->text.data, "fromkeys", 8) == 0 &&
                call->left && call->left->kind == TY_EXPR_VAR && call->left->text.len == 4 && memcmp(call->left->text.data, "dict", 4) == 0) {
                TyExpr *helper = expr_new(TY_EXPR_CALL);
                TyExpr *callee = expr_new(TY_EXPR_VAR);
                if (!helper || !callee) { ty_expr_free(helper); ty_expr_free(callee); ty_expr_free(call); return -1; }
                callee->text = ty_string_from_cstr("__tyrion_dict_fromkeys");
                helper->left = callee;
                for (size_t i = 0; i < call->children.len; i++) {
                    if (expr_child_push(helper, call->children.items[i]) != 0) { call->children.items[i] = NULL; ty_expr_free(helper); ty_expr_free(call); return -1; }
                    call->children.items[i] = NULL;
                }
                if (helper->children.len == 1) {
                    TyExpr *none = expr_new(TY_EXPR_NONE);
                    if (!none || expr_child_push(helper, none) != 0) { ty_expr_free(none); ty_expr_free(helper); ty_expr_free(call); return -1; }
                }
                ty_expr_free(call->left); call->left = NULL;
                ty_expr_free(call);
                *out = helper;
                continue;
            }
            *out = call;
            continue;
        }
        if (ast_match(parser, TY_TOKEN_LBRACKET)) {
            TyExpr *idx = expr_new(TY_EXPR_INDEX);
            if (!idx) return -1;
            idx->left = *out;
            *out = NULL;
            if (ast_peek(parser) == TY_TOKEN_COLON) {
                idx->kind = TY_EXPR_SLICE;
                parser->pos++;
                if (ast_peek(parser) != TY_TOKEN_RBRACKET) {
                    TyExpr *stop_expr = NULL;
                    if (ast_parse_or(parser, &stop_expr) != 0 ||
                        expr_child_push(idx, stop_expr) != 0) {
                        ty_expr_free(stop_expr);
                        ty_expr_free(idx);
                        return -1;
                    }
                }
            } else {
                if (ast_parse_or(parser, &idx->right) != 0) {
                    ty_expr_free(idx);
                    return -1;
                }
                if (ast_match(parser, TY_TOKEN_COLON)) {
                    TyExpr *slice = idx;
                    slice->kind = TY_EXPR_SLICE;
                    if (ast_peek(parser) != TY_TOKEN_RBRACKET) {
                        TyExpr *end_expr = NULL;
                        if (ast_parse_or(parser, &end_expr) != 0 || expr_child_push(slice, end_expr) != 0) {
                            ty_expr_free(end_expr);
                            ty_expr_free(slice);
                            return -1;
                        }
                    }
                }
            }
            if (!ast_match(parser, TY_TOKEN_RBRACKET)) {
                ty_expr_free(idx);
                return -1;
            }
            *out = idx;
            continue;
        }
        return 0;
    }
}

static int ast_parse_binary_layer(AstParser *parser, TyExpr **out, int level);
static int ast_parse_power(AstParser *parser, TyExpr **out);

static int ast_parse_unary(AstParser *parser, TyExpr **out) {
    if (ast_peek(parser) == TY_TOKEN_KW_NOT || ast_peek(parser) == TY_TOKEN_MINUS || ast_peek(parser) == TY_TOKEN_TILDE) {
        TyTokenKind op = ast_peek(parser);
        parser->pos++;
        TyExpr *expr = expr_new(TY_EXPR_UNARY);
        if (!expr) return -1;
        expr->op = op;
        if (ast_parse_unary(parser, &expr->left) != 0) {
            ty_expr_free(expr);
            return -1;
        }
        *out = expr;
        return 0;
    }
    return ast_parse_power(parser, out);
}

static bool ast_level_op(TyTokenKind kind, int level) {
    if (level == 0) return kind == TY_TOKEN_STAR || kind == TY_TOKEN_SLASH || kind == TY_TOKEN_FLOOR || kind == TY_TOKEN_PERCENT;
    if (level == 1) return kind == TY_TOKEN_PLUS || kind == TY_TOKEN_MINUS;
    if (level == 2) return kind == TY_TOKEN_LSHIFT || kind == TY_TOKEN_RSHIFT;
    if (level == 3) return kind == TY_TOKEN_AMP;
    if (level == 4) return kind == TY_TOKEN_CARET;
    if (level == 5) return kind == TY_TOKEN_PIPE;
    if (level == 6) return is_cmp_operator(kind);
    if (level == 7) return kind == TY_TOKEN_KW_AND;
    return kind == TY_TOKEN_KW_OR;
}

/* Exponentiation binds tighter than multiplication, associates to the right,
 * and has lower precedence than a leading unary operator on its left.  Using
 * unary for the right operand also permits forms such as 2 ** -1. */
static int ast_parse_power(AstParser *parser, TyExpr **out) {
    if (ast_parse_postfix(parser, out) != 0) return -1;
    if (ast_peek(parser) != TY_TOKEN_POW) return 0;
    parser->pos++;
    TyExpr *right = NULL;
    if (ast_parse_unary(parser, &right) != 0) {
        ty_expr_free(*out);
        *out = NULL;
        return -1;
    }
    TyExpr *binary = expr_new(TY_EXPR_BINARY);
    if (!binary) {
        ty_expr_free(right);
        ty_expr_free(*out);
        *out = NULL;
        return -1;
    }
    binary->op = TY_TOKEN_POW;
    binary->left = *out;
    binary->right = right;
    *out = binary;
    return 0;
}

static int ast_parse_binary_layer(AstParser *parser, TyExpr **out, int level) {
    int rc = level == 0 ? ast_parse_unary(parser, out) : ast_parse_binary_layer(parser, out, level - 1);
    if (rc != 0) return -1;
    while (ast_level_op(ast_peek(parser), level)) {
        TyTokenKind op = ast_peek(parser);
        parser->pos++;
        TyExpr *right = NULL;
        rc = level == 0 ? ast_parse_unary(parser, &right) : ast_parse_binary_layer(parser, &right, level - 1);
        if (rc != 0) {
            ty_expr_free(right);
            return -1;
        }
        TyExpr *binary = expr_new(TY_EXPR_BINARY);
        if (!binary) {
            ty_expr_free(right);
            return -1;
        }
        binary->op = op;
        binary->left = *out;
        binary->right = right;
        *out = binary;
    }
    return 0;
}

static int ast_parse_or(AstParser *parser, TyExpr **out) {
    return ast_parse_binary_layer(parser, out, 8);
}

static bool is_cmp_operator(TyTokenKind kind) {
    return kind == TY_TOKEN_EQEQ || kind == TY_TOKEN_NE || kind == TY_TOKEN_LT ||
           kind == TY_TOKEN_LE || kind == TY_TOKEN_GT || kind == TY_TOKEN_GE ||
           kind == TY_TOKEN_KW_IN;
}

static size_t find_line_end(const TyTokenList *tokens, size_t i, size_t end) {
    int depth = 0;
    while (i < end && i < tokens->len) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth > 0) depth--;
        } else if (depth == 0 && is_expr_stop(kind)) {
            break;
        }
        i++;
    }
    return i;
}

static size_t find_header_colon(const TyTokenList *tokens, size_t i, size_t end) {
    int depth = 0;
    while (i < end && i < tokens->len) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth > 0) depth--;
        } else if (depth == 0 && kind == TY_TOKEN_COLON) {
            return i;
        } else if (depth == 0 && is_expr_stop(kind)) {
            return i;
        }
        i++;
    }
    return i;
}

static size_t find_assignment_eq(const TyTokenList *tokens, size_t i, size_t end) {
    int depth = 0;
    while (i < end && i < tokens->len) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth > 0) depth--;
        } else if (depth == 0 && (kind == TY_TOKEN_EQ || kind == TY_TOKEN_PLUSEQ || kind == TY_TOKEN_PIPEEQ || kind == TY_TOKEN_FLOOREQ || kind == TY_TOKEN_POWEQ || kind == TY_TOKEN_AMPEQ || kind == TY_TOKEN_CARETEQ || kind == TY_TOKEN_LSHIFTEQ || kind == TY_TOKEN_RSHIFTEQ)) {
            return i;
        } else if (depth == 0 && is_expr_stop(kind)) {
            return end;
        }
        i++;
    }
    return end;
}

size_t ty_tokens_line_end(const TyTokenList *tokens, size_t start, size_t end) {
    return find_line_end(tokens, start, end);
}

size_t ty_tokens_header_colon(const TyTokenList *tokens, size_t start, size_t end) {
    return find_header_colon(tokens, start, end);
}

size_t ty_tokens_assignment_eq(const TyTokenList *tokens, size_t start, size_t end) {
    return find_assignment_eq(tokens, start, end);
}

static void expression_inventory_add(const TyExpr *expr, TyExprInventory *inventory) {
    if (!expr || !inventory) return;
    inventory->expression_count++;
    switch (expr->kind) {
        case TY_EXPR_NONE:
        case TY_EXPR_BOOL:
        case TY_EXPR_INT:
        case TY_EXPR_FLOAT:
        case TY_EXPR_STRING:
            inventory->literal_count++;
            break;
        case TY_EXPR_VAR:
            inventory->variable_count++;
            break;
        case TY_EXPR_CALL:
            inventory->call_count++;
            break;
        case TY_EXPR_METHOD_CALL:
            inventory->method_call_count++;
            break;
        case TY_EXPR_INDEX:
        case TY_EXPR_SLICE:
            inventory->index_count++;
            break;
        case TY_EXPR_LIST:
        case TY_EXPR_TUPLE:
        case TY_EXPR_SET:
        case TY_EXPR_LIST_COMP:
            inventory->list_count++;
            break;
        case TY_EXPR_DICT:
        case TY_EXPR_DICT_COMP:
            inventory->dict_count++;
            break;
        case TY_EXPR_BINARY:
            inventory->binary_count++;
            break;
        case TY_EXPR_UNARY:
            inventory->unary_count++;
            break;
        default:
            break;
    }
    expression_inventory_add(expr->left, inventory);
    expression_inventory_add(expr->right, inventory);
    for (size_t i = 0; i < expr->children.len; i++) {
        expression_inventory_add(expr->children.items[i], inventory);
    }
}

static void parse_expression_range(const TyTokenList *tokens, size_t start, size_t end, TyExprInventory *inventory) {
    while (start < end && start < tokens->len && is_trivia(tokens->items[start].kind)) start++;
    while (end > start && is_trivia(tokens->items[end - 1].kind)) end--;
    if (start >= end) return;
    TyExpr *expr = NULL;
    if (ty_parse_expression_tokens(tokens, start, end, &expr) != 0) {
        if (inventory->parse_error_count < 20 && start < tokens->len) {
            fprintf(stderr, "expr parse error at %zu:%zu near", tokens->items[start].line, tokens->items[start].column);
            size_t limit = end < start + 12 ? end : start + 12;
            for (size_t i = start; i < limit && i < tokens->len; i++) {
                const TyToken *t = &tokens->items[i];
                if (t->lexeme && t->len > 0) fprintf(stderr, " %.*s", (int)t->len, t->lexeme);
                else fprintf(stderr, " <%s>", ty_token_kind_name(t->kind));
            }
            fprintf(stderr, "\n");
        }
        inventory->parse_error_count++;
        return;
    }
    expression_inventory_add(expr, inventory);
    ty_expr_free(expr);
}

int ty_parse_expression_tokens(const TyTokenList *tokens, size_t start, size_t end, TyExpr **out) {
    if (!tokens || !out || start > end || end > tokens->len) return -1;
    *out = NULL;
    while (start < end && is_trivia(tokens->items[start].kind)) start++;
    while (end > start && is_trivia(tokens->items[end - 1].kind)) end--;
    AstParser parser;
    parser.tokens = tokens;
    parser.pos = start;
    parser.end = end;
    if (ast_parse_or(&parser, out) != 0 || parser.pos != end) {
        ty_expr_free(*out);
        *out = NULL;
        return -1;
    }
    return 0;
}

int ty_parse_expression_text(const char *text, TyExpr **out) {
    if (!text || !out) return -1;
    TySource source;
    memset(&source, 0, sizeof(source));
    source.path = (char *)"<expr>";
    source.text = (char *)text;
    source.len = strlen(text);
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) return -1;
    size_t end = tokens.len;
    if (end > 0 && tokens.items[end - 1].kind == TY_TOKEN_EOF) end--;
    int rc = ty_parse_expression_tokens(&tokens, 0, end, out);
    ty_token_list_free(&tokens);
    return rc;
}

static void parse_statement_expression_inventory(const TyTokenList *tokens, size_t i, size_t end, TyExprInventory *inventory) {
    TyTokenKind kind = tokens->items[i].kind;
    if (kind == TY_TOKEN_KW_RETURN || kind == TY_TOKEN_KW_RAISE) {
        parse_expression_range(tokens, i + 1, find_line_end(tokens, i + 1, end), inventory);
        return;
    }
    if (kind == TY_TOKEN_KW_YIELD) {
        parse_expression_range(tokens, i + 1, find_line_end(tokens, i + 1, end), inventory);
        return;
    }
    if (kind == TY_TOKEN_KW_ELSE || kind == TY_TOKEN_KW_BREAK || kind == TY_TOKEN_KW_CONTINUE) {
        return;
    }
    if (kind == TY_TOKEN_KW_IF || kind == TY_TOKEN_KW_ELIF || kind == TY_TOKEN_KW_WHILE) {
        parse_expression_range(tokens, i + 1, find_header_colon(tokens, i + 1, end), inventory);
        return;
    }
    if (kind == TY_TOKEN_KW_FOR) {
        size_t scan = i + 1;
        while (scan < end && tokens->items[scan].kind != TY_TOKEN_KW_IN && !is_expr_stop(tokens->items[scan].kind)) scan++;
        if (scan < end && tokens->items[scan].kind == TY_TOKEN_KW_IN) {
            parse_expression_range(tokens, scan + 1, find_header_colon(tokens, scan + 1, end), inventory);
        }
        return;
    }
    if (kind == TY_TOKEN_KW_WITH) {
        size_t scan = i + 1;
        while (scan < end && tokens->items[scan].kind != TY_TOKEN_KW_AS && !is_expr_stop(tokens->items[scan].kind)) scan++;
        if (scan > i + 1) {
            parse_expression_range(tokens, i + 1, scan, inventory);
        }
        return;
    }
    size_t line_end = find_line_end(tokens, i, end);
    size_t eq = find_assignment_eq(tokens, i, line_end);
    if (eq < line_end) {
        parse_expression_range(tokens, eq + 1, line_end, inventory);
        return;
    }
    parse_expression_range(tokens, i, line_end, inventory);
}

static TyStmtKind classify_statement(const TyTokenList *tokens, size_t i, size_t end) {
    TyTokenKind kind = tokens->items[i].kind;
    if (kind == TY_TOKEN_KW_RETURN) return TY_STMT_RETURN;
    if (kind == TY_TOKEN_KW_RAISE) return TY_STMT_RAISE;
    if (kind == TY_TOKEN_KW_YIELD) return TY_STMT_YIELD;
    if (kind == TY_TOKEN_KW_IF) return TY_STMT_IF;
    if (kind == TY_TOKEN_KW_ELIF) return TY_STMT_ELIF;
    if (kind == TY_TOKEN_KW_ELSE) return TY_STMT_ELSE;
    if (kind == TY_TOKEN_KW_WHILE) return TY_STMT_WHILE;
    if (kind == TY_TOKEN_KW_FOR) return TY_STMT_FOR;
    if (kind == TY_TOKEN_KW_WITH) return TY_STMT_WITH;
    if (kind == TY_TOKEN_KW_CLASS) return TY_STMT_CLASS;
    if (kind == TY_TOKEN_KW_TRY) return TY_STMT_TRY;
    if (kind == TY_TOKEN_KW_EXCEPT) return TY_STMT_EXCEPT;
    if (kind == TY_TOKEN_KW_FINALLY) return TY_STMT_FINALLY;
    if (kind == TY_TOKEN_KW_BREAK) return TY_STMT_BREAK;
    if (kind == TY_TOKEN_KW_CONTINUE) return TY_STMT_CONTINUE;
    if (kind == TY_TOKEN_KW_DEL) return TY_STMT_EXPR;
    size_t line_end = find_line_end(tokens, i, end);
    if (find_assignment_eq(tokens, i, line_end) < line_end) return TY_STMT_ASSIGN;
    if (kind == TY_TOKEN_IDENTIFIER || kind == TY_TOKEN_INT || kind == TY_TOKEN_FLOAT || kind == TY_TOKEN_STRING ||
        kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE ||
        kind == TY_TOKEN_KW_TRUE || kind == TY_TOKEN_KW_FALSE || kind == TY_TOKEN_KW_NONE ||
        kind == TY_TOKEN_MINUS || kind == TY_TOKEN_KW_NOT) {
        return TY_STMT_EXPR;
    }
    return TY_STMT_UNKNOWN;
}

static void statement_inventory_add(TyStmtInventory *inventory, TyStmtKind kind) {
    inventory->statement_count++;
    switch (kind) {
        case TY_STMT_ASSIGN: inventory->assign_count++; break;
        case TY_STMT_EXPR: inventory->expr_count++; break;
        case TY_STMT_RETURN: inventory->return_count++; break;
        case TY_STMT_RAISE: inventory->raise_count++; break;
        case TY_STMT_IF: inventory->if_count++; break;
        case TY_STMT_ELIF: inventory->elif_count++; break;
        case TY_STMT_ELSE: inventory->else_count++; break;
        case TY_STMT_WHILE: inventory->while_count++; break;
        case TY_STMT_FOR: inventory->for_count++; break;
        case TY_STMT_WITH: inventory->with_count++; break;
        case TY_STMT_CLASS: inventory->class_count++; break;
        case TY_STMT_TRY:
        case TY_STMT_EXCEPT:
        case TY_STMT_FINALLY:
            break;
        case TY_STMT_YIELD:
            break;
        case TY_STMT_BREAK: inventory->break_count++; break;
        case TY_STMT_CONTINUE: inventory->continue_count++; break;
        default: inventory->unknown_count++; break;
    }
}

static int stmt_push(TyStmtList *list, TyStmt stmt) {
    if (list->len == list->cap) {
        size_t next = list->cap == 0 ? 1024 : list->cap * 2;
        TyStmt *items = (TyStmt *)realloc(list->items, next * sizeof(TyStmt));
        if (!items) return -1;
        list->items = items;
        list->cap = next;
    }
    list->items[list->len++] = stmt;
    return 0;
}

static size_t stmt_lower_bound(
    const TyStmtList *statements,
    size_t start,
    size_t end,
    size_t token_index
) {
    while (start < end) {
        size_t middle = start + (end - start) / 2u;
        if (statements->items[middle].token_start < token_index) start = middle + 1u;
        else end = middle;
    }
    return start;
}

static void stmt_resolve_body_ranges(TyStmtList *statements) {
    size_t top_end = statements->len;
    for (size_t fn = 0; fn < statements->function_range_count; fn++) {
        if (statements->function_start[fn] != SIZE_MAX) {
            top_end = statements->function_start[fn];
            break;
        }
    }
    for (size_t i = 0; i < statements->len; i++) {
        TyStmt *stmt = &statements->items[i];
        size_t group_start = 0;
        size_t group_end = top_end;
        if (stmt->function_index != SIZE_MAX &&
            stmt->function_index < statements->function_range_count) {
            size_t fn = stmt->function_index;
            group_start = statements->function_start[fn];
            group_end = statements->function_end[fn];
            if (group_start == SIZE_MAX || group_end == SIZE_MAX) {
                group_start = group_end = 0;
            }
        }
        stmt->body_statement_start = stmt_lower_bound(
            statements,
            group_start,
            group_end,
            stmt->body.token_start
        );
        stmt->body_statement_end = stmt_lower_bound(
            statements,
            stmt->body_statement_start,
            group_end,
            stmt->body.token_end
        );
    }
}

static TyBlock statement_body_span(const TyTokenList *tokens, size_t line_end, size_t function_end) {
    TyBlock body;
    body.token_start = line_end;
    body.token_end = line_end;
    size_t i = line_end;
    while (i < function_end && i < tokens->len && tokens->items[i].kind == TY_TOKEN_NEWLINE) i++;
    if (i >= function_end || i >= tokens->len || tokens->items[i].kind != TY_TOKEN_INDENT) return body;
    size_t depth = 1;
    body.token_start = i + 1;
    i++;
    while (i < function_end && i < tokens->len && depth > 0) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_INDENT) depth++;
        else if (kind == TY_TOKEN_DEDENT) {
            depth--;
            if (depth == 0) break;
        }
        i++;
    }
    body.token_end = i;
    return body;
}

static size_t skip_balanced_header(const TyTokenList *tokens, size_t i) {
    int depth = 0;
    while (i < tokens->len) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth > 0) depth--;
        } else if (depth == 0 && kind == TY_TOKEN_COLON) {
            return i;
        } else if (depth == 0 && (kind == TY_TOKEN_NEWLINE || kind == TY_TOKEN_EOF)) {
            return i;
        }
        i++;
    }
    return i;
}

static size_t skip_default_param_expr(const TyTokenList *tokens, size_t i, size_t end) {
    int depth = 0;
    while (i < end && i < tokens->len) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth == 0 && kind == TY_TOKEN_RPAREN) break;
            if (depth > 0) depth--;
        } else if (depth == 0 && (kind == TY_TOKEN_COMMA || kind == TY_TOKEN_NEWLINE || kind == TY_TOKEN_EOF)) {
            break;
        }
        i++;
    }
    return i;
}

static size_t parse_block_span(const TyTokenList *tokens, size_t after_colon, TyBlock *out) {
    size_t i = after_colon;
    while (i < tokens->len && tokens->items[i].kind == TY_TOKEN_NEWLINE) i++;
    if (i < tokens->len && tokens->items[i].kind == TY_TOKEN_INDENT) {
        size_t body_start = i + 1;
        size_t depth = 1;
        i++;
        while (i < tokens->len && depth > 0) {
            TyTokenKind kind = tokens->items[i].kind;
            if (kind == TY_TOKEN_INDENT) depth++;
            else if (kind == TY_TOKEN_DEDENT) {
                depth--;
                if (depth == 0) break;
            }
            i++;
        }
        out->token_start = body_start;
        out->token_end = i;
        return i < tokens->len ? i + 1 : i;
    }

    out->token_start = i;
    i = skip_to_next_statement(tokens, i);
    out->token_end = i;
    return i;
}

static int parse_function(const TyTokenList *tokens, size_t *index, TyFunction *out) {
    memset(out, 0, sizeof(*out));
    size_t i = *index;
    if (i + 3 >= tokens->len || tokens->items[i].kind != TY_TOKEN_KW_DEF) return -1;
    out->line = tokens->items[i].line;
    out->column = tokens->items[i].column;
    i++;
    if (tokens->items[i].kind != TY_TOKEN_IDENTIFIER) return -1;
    out->name = ty_string_copy(tokens->items[i].lexeme, tokens->items[i].len);
    if (!out->name.data) return -1;
    i++;
    if (tokens->items[i].kind != TY_TOKEN_LPAREN) return -1;
    i++;
    while (i < tokens->len && tokens->items[i].kind != TY_TOKEN_RPAREN) {
        bool vararg = false;
        if (tokens->items[i].kind == TY_TOKEN_STAR) {
            vararg = true;
            i++;
        }
        if (i < tokens->len && tokens->items[i].kind == TY_TOKEN_IDENTIFIER) {
            TyParam param;
            memset(&param, 0, sizeof(param));
            param.vararg = vararg;
            param.name = ty_string_copy(tokens->items[i].lexeme, tokens->items[i].len);
            if (!param.name.data) return -1;
            if (param_push(out, param) != 0) {
                ty_string_free(&param.name);
                return -1;
            }
            i++;
            if (i < tokens->len && tokens->items[i].kind == TY_TOKEN_EQ) {
                TyParam *stored = &out->params[out->param_count - 1];
                stored->has_default = true;
                stored->default_start = i + 1;
                stored->default_end = skip_default_param_expr(tokens, i + 1, tokens->len);
                if (stored->default_start >= stored->default_end) return -1;
                i = stored->default_end;
            }
            if (tokens->items[i].kind == TY_TOKEN_COMMA) i++;
            continue;
        }
        return -1;
    }
    if (i >= tokens->len || tokens->items[i].kind != TY_TOKEN_RPAREN) return -1;
    i++;
    if (i >= tokens->len || tokens->items[i].kind != TY_TOKEN_COLON) return -1;
    i++;
    i = parse_block_span(tokens, i, &out->body);
    *index = i;
    return 0;
}

static int function_rename_qualified(TyFunction *function, TyString class_name, TyString method_name) {
    size_t len = class_name.len + 1u + method_name.len;
    char *data = (char *)malloc(len + 1u);
    if (!data) return -1;
    memcpy(data, class_name.data, class_name.len);
    data[class_name.len] = '.';
    memcpy(data + class_name.len + 1u, method_name.data, method_name.len);
    data[len] = '\0';
    ty_string_free(&function->name);
    function->name.data = data;
    function->name.len = len;
    return 0;
}

static int parse_class(const TyTokenList *tokens, size_t *index, TyProgram *program) {
    size_t i = *index;
    if (i + 2 >= tokens->len || tokens->items[i].kind != TY_TOKEN_KW_CLASS) return -1;
    TyClass klass;
    memset(&klass, 0, sizeof(klass));
    klass.line = tokens->items[i].line;
    klass.column = tokens->items[i].column;
    i++;
    if (tokens->items[i].kind != TY_TOKEN_IDENTIFIER) return -1;
    klass.name = ty_string_copy(tokens->items[i].lexeme, tokens->items[i].len);
    if (!klass.name.data) return -1;
    size_t colon = skip_balanced_header(tokens, i);
    if (colon >= tokens->len || tokens->items[colon].kind != TY_TOKEN_COLON) {
        ty_string_free(&klass.name);
        return -1;
    }
    i = parse_block_span(tokens, colon + 1, &klass.body);
    if (class_push(program, klass) != 0) {
        ty_string_free(&klass.name);
        return -1;
    }
    size_t scan = klass.body.token_start;
    while (scan < klass.body.token_end && scan < tokens->len) {
        if (tokens->items[scan].kind == TY_TOKEN_KW_DEF) {
            TyFunction method;
            size_t method_index = scan;
            if (parse_function(tokens, &method_index, &method) != 0) return -1;
            TyString original = ty_string_copy(method.name.data, method.name.len);
            if (!original.data || function_rename_qualified(&method, klass.name, original) != 0) {
                ty_string_free(&original);
                for (size_t p = 0; p < method.param_count; p++) ty_string_free(&method.params[p].name);
                free(method.params);
                ty_string_free(&method.name);
                return -1;
            }
            ty_string_free(&original);
            if (function_push(program, method) != 0) {
                for (size_t p = 0; p < method.param_count; p++) ty_string_free(&method.params[p].name);
                free(method.params);
                ty_string_free(&method.name);
                return -1;
            }
            scan = method_index;
            continue;
        }
        scan++;
    }
    *index = i;
    return 0;
}

int ty_parse_program(const TyTokenList *tokens, TyProgram *out) {
    if (!tokens || !out) return -1;
    memset(out, 0, sizeof(*out));
    size_t i = 0;
    while (i < tokens->len) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_EOF) break;
        if (is_trivia(kind)) {
            i++;
            continue;
        }
        if (kind == TY_TOKEN_KW_DEF) {
            TyFunction function;
            if (parse_function(tokens, &i, &function) != 0) {
                ty_program_free(out);
                return -1;
            }
            if (function_push(out, function) != 0) {
                for (size_t p = 0; p < function.param_count; p++) ty_string_free(&function.params[p].name);
                free(function.params);
                ty_string_free(&function.name);
                ty_program_free(out);
                return -1;
            }
            continue;
        }
        if (kind == TY_TOKEN_KW_CLASS) {
            if (parse_class(tokens, &i, out) != 0) {
                ty_program_free(out);
                return -1;
            }
            continue;
        }
        out->top_level_stmt_count++;
        i = skip_to_next_statement(tokens, i);
    }
    if (function_index_build(out) != 0) {
        ty_program_free(out);
        return -1;
    }
    return 0;
}

void ty_program_free(TyProgram *program) {
    if (!program) return;
    for (size_t i = 0; i < program->function_count; i++) {
        TyFunction *function = &program->functions[i];
        ty_string_free(&function->name);
        for (size_t p = 0; p < function->param_count; p++) ty_string_free(&function->params[p].name);
        free(function->params);
    }
    free(program->functions);
    for (size_t i = 0; i < program->class_count; i++) {
        ty_string_free(&program->classes[i].name);
    }
    free(program->classes);
    free(program->function_index);
    memset(program, 0, sizeof(*program));
}

const TyFunction *ty_program_find_function(const TyProgram *program, const char *name) {
    if (!program || !name) return NULL;
    size_t len = strlen(name);
    if (program->function_index && program->function_index_capacity > 0) {
        uint64_t hash = function_name_hash(name, len);
        size_t capacity = program->function_index_capacity;
        size_t slot = (size_t)hash & (capacity - 1);
        for (size_t probes = 0; probes < capacity; probes++) {
            const TyFunctionIndexEntry *entry = &program->function_index[slot];
            if (!entry->occupied) {
                ty_runtime_stats_note_function_lookup(probes + 1);
                return NULL;
            }
            const TyFunction *function = &program->functions[entry->function_index];
            if (entry->hash == hash && function->name.len == len &&
                memcmp(function->name.data, name, len) == 0) {
                ty_runtime_stats_note_function_lookup(probes + 1);
                return function;
            }
            slot = (slot + 1) & (capacity - 1);
        }
        ty_runtime_stats_note_function_lookup(capacity);
        return NULL;
    }
    for (size_t i = 0; i < program->function_count; i++) {
        const TyFunction *function = &program->functions[i];
        if (function->name.len == len && memcmp(function->name.data, name, len) == 0) {
            ty_runtime_stats_note_function_lookup(i + 1);
            return function;
        }
    }
    ty_runtime_stats_note_function_lookup(program->function_count);
    return NULL;
}

const TyClass *ty_program_find_class(const TyProgram *program, const char *name) {
    if (!program || !name) return NULL;
    size_t len = strlen(name);
    for (size_t i = 0; i < program->class_count; i++) {
        const TyClass *klass = &program->classes[i];
        if (klass->name.len == len && memcmp(klass->name.data, name, len) == 0) return klass;
    }
    return NULL;
}

void ty_program_summary_print(const TyProgram *program, const char *path) {
    if (!program) return;
    const TyFunction *cli_main = ty_program_find_function(program, "cli_main");
    const TyFunction *selfhost_native_build = ty_program_find_function(program, "selfhost_native_build");
    printf("source=%s\n", path ? path : "<unknown>");
    printf("function_count=%zu\n", program->function_count);
    printf("class_count=%zu\n", program->class_count);
    printf("top_level_stmt_count=%zu\n", program->top_level_stmt_count);
    printf("has_cli_main=%d\n", cli_main ? 1 : 0);
    printf("has_selfhost_native_build=%d\n", selfhost_native_build ? 1 : 0);
    if (program->function_count > 0) {
        const TyFunction *first = &program->functions[0];
        const TyFunction *last = &program->functions[program->function_count - 1];
        printf("first_function=%s/%zu@%zu\n", first->name.data, first->param_count, first->line);
        printf("last_function=%s/%zu@%zu\n", last->name.data, last->param_count, last->line);
    }
}

TyExprInventory ty_expression_inventory(const TyTokenList *tokens, const TyProgram *program) {
    TyExprInventory inv;
    memset(&inv, 0, sizeof(inv));
    if (!tokens || !program) return inv;
    for (size_t fn = 0; fn < program->function_count; fn++) {
        const TyFunction *function = &program->functions[fn];
        size_t i = function->body.token_start;
        while (i < function->body.token_end && i < tokens->len) {
            TyTokenKind kind = tokens->items[i].kind;
            if (is_trivia(kind)) {
                i++;
                continue;
            }
            parse_statement_expression_inventory(tokens, i, function->body.token_end, &inv);
            i = skip_to_next_statement(tokens, i);
        }
    }
    return inv;
}

int ty_parse_statement_list(const TyTokenList *tokens, const TyProgram *program, TyStmtList *out) {
    if (!tokens || !program || !out) return -1;
    memset(out, 0, sizeof(*out));
    if (program->function_count > 0) {
        if (program->function_count > SIZE_MAX / sizeof(size_t)) return -1;
        out->function_start = (size_t *)malloc(program->function_count * sizeof(size_t));
        out->function_end = (size_t *)malloc(program->function_count * sizeof(size_t));
        if (!out->function_start || !out->function_end) {
            ty_stmt_list_free(out);
            return -1;
        }
        out->function_range_count = program->function_count;
        for (size_t fn = 0; fn < program->function_count; fn++) {
            out->function_start[fn] = SIZE_MAX;
            out->function_end[fn] = SIZE_MAX;
        }
    }
    size_t top_depth = 0;
    for (size_t top = 0; top < tokens->len; top++) {
        TyTokenKind token_kind = tokens->items[top].kind;
        if (token_kind == TY_TOKEN_EOF) break;
        if (token_kind == TY_TOKEN_INDENT) {
            top_depth++;
            continue;
        }
        if (token_kind == TY_TOKEN_DEDENT) {
            if (top_depth > 0) top_depth--;
            continue;
        }
        if (is_trivia(token_kind)) {
            continue;
        }
        if (token_kind == TY_TOKEN_KW_DEF || token_kind == TY_TOKEN_KW_CLASS) {
            size_t colon = skip_balanced_header(tokens, top);
            top = colon < tokens->len && tokens->items[colon].kind == TY_TOKEN_COLON ? colon + 1 : colon;
            TyBlock ignored;
            top = parse_block_span(tokens, top, &ignored);
            if (top > 0) top--;
            continue;
        }
        size_t line_end = find_line_end(tokens, top, tokens->len);
        TyStmt stmt;
        memset(&stmt, 0, sizeof(stmt));
        stmt.kind = classify_statement(tokens, top, tokens->len);
        stmt.function_index = SIZE_MAX;
        stmt.token_start = top;
        stmt.token_end = line_end;
        stmt.header_colon = find_header_colon(tokens, top + 1, line_end);
        stmt.body = statement_body_span(tokens, line_end, tokens->len);
        stmt.depth = top_depth;
        stmt.line = tokens->items[top].line;
        stmt.column = tokens->items[top].column;
        if (stmt_push(out, stmt) != 0) {
            ty_stmt_list_free(out);
            return -1;
        }
        top = skip_to_next_statement(tokens, top);
        if (top > 0) top--;
    }
    for (size_t fn = 0; fn < program->function_count; fn++) {
        const TyFunction *function = &program->functions[fn];
        size_t depth = 0;
        for (size_t i = function->body.token_start; i < function->body.token_end && i < tokens->len; i++) {
            TyTokenKind token_kind = tokens->items[i].kind;
            if (token_kind == TY_TOKEN_INDENT) {
                depth++;
                continue;
            }
            if (token_kind == TY_TOKEN_DEDENT) {
                if (depth > 0) depth--;
                continue;
            }
            if (token_kind == TY_TOKEN_NEWLINE) continue;
            size_t line_end = find_line_end(tokens, i, function->body.token_end);
            TyStmtKind stmt_kind = classify_statement(tokens, i, function->body.token_end);
            TyStmt stmt;
            memset(&stmt, 0, sizeof(stmt));
            stmt.kind = stmt_kind;
            stmt.function_index = fn;
            stmt.token_start = i;
            stmt.token_end = line_end;
            stmt.header_colon = find_header_colon(tokens, i + 1, line_end);
            stmt.body = statement_body_span(tokens, line_end, function->body.token_end);
            stmt.depth = depth;
            stmt.line = tokens->items[i].line;
            stmt.column = tokens->items[i].column;
            if (stmt_push(out, stmt) != 0) {
                ty_stmt_list_free(out);
                return -1;
            }
            if (out->function_start[fn] == SIZE_MAX) out->function_start[fn] = out->len - 1;
            out->function_end[fn] = out->len;
            i = skip_to_next_statement(tokens, i);
            if (i > 0) i--;
        }
    }
    stmt_resolve_body_ranges(out);
    return 0;
}

static size_t expression_cache_hash(size_t start, size_t end) {
    uint64_t value = (uint64_t)start * UINT64_C(11400714819323198485);
    value ^= (uint64_t)end + UINT64_C(0x9e3779b97f4a7c15) + (value << 6) + (value >> 2);
    return (size_t)value;
}

static int expression_cache_grow(TyStmtList *statements) {
    size_t next_cap = statements->expression_cache_cap == 0 ? 256 : statements->expression_cache_cap * 2;
    if (next_cap < statements->expression_cache_cap || next_cap > SIZE_MAX / sizeof(TyParsedExprEntry)) return -1;
    TyParsedExprEntry *next = (TyParsedExprEntry *)calloc(next_cap, sizeof(*next));
    if (!next) return -1;
    for (size_t i = 0; i < statements->expression_cache_cap; i++) {
        TyParsedExprEntry entry = statements->expression_cache[i];
        if (!entry.occupied) continue;
        size_t slot = expression_cache_hash(entry.start, entry.end) & (next_cap - 1u);
        while (next[slot].occupied) slot = (slot + 1u) & (next_cap - 1u);
        next[slot] = entry;
    }
    free(statements->expression_cache);
    statements->expression_cache = next;
    statements->expression_cache_cap = next_cap;
    return 0;
}

int ty_statement_expression_cached(
    const TyTokenList *tokens,
    TyStmtList *statements,
    size_t start,
    size_t end,
    const TyExpr **out
) {
    if (!tokens || !statements || !out || start > end || end > tokens->len) return -1;
    if (statements->expression_cache_cap == 0 ||
        (statements->expression_cache_len + 1u) * 10u >= statements->expression_cache_cap * 7u) {
        if (expression_cache_grow(statements) != 0) return -1;
    }
    size_t slot = expression_cache_hash(start, end) & (statements->expression_cache_cap - 1u);
    while (statements->expression_cache[slot].occupied) {
        TyParsedExprEntry *entry = &statements->expression_cache[slot];
        if (entry->start == start && entry->end == end) {
            *out = entry->expr;
            return 0;
        }
        slot = (slot + 1u) & (statements->expression_cache_cap - 1u);
    }
    TyExpr *expr = NULL;
    if (ty_parse_expression_tokens(tokens, start, end, &expr) != 0) return -1;
    TyParsedExprEntry *entry = &statements->expression_cache[slot];
    entry->start = start;
    entry->end = end;
    entry->expr = expr;
    entry->occupied = true;
    statements->expression_cache_len++;
    *out = expr;
    return 0;
}

void ty_stmt_list_free(TyStmtList *statements) {
    if (!statements) return;
    for (size_t i = 0; i < statements->expression_cache_cap; i++) {
        if (statements->expression_cache[i].occupied) ty_expr_free(statements->expression_cache[i].expr);
    }
    free(statements->expression_cache);
    free(statements->items);
    free(statements->function_start);
    free(statements->function_end);
    memset(statements, 0, sizeof(*statements));
}

void ty_expression_inventory_print(const TyExprInventory *inventory, const char *path) {
    if (!inventory) return;
    printf("source=%s\n", path ? path : "<unknown>");
    printf("expression_count=%zu\n", inventory->expression_count);
    printf("literal_count=%zu\n", inventory->literal_count);
    printf("variable_count=%zu\n", inventory->variable_count);
    printf("call_count=%zu\n", inventory->call_count);
    printf("method_call_count=%zu\n", inventory->method_call_count);
    printf("index_count=%zu\n", inventory->index_count);
    printf("list_count=%zu\n", inventory->list_count);
    printf("dict_count=%zu\n", inventory->dict_count);
    printf("binary_count=%zu\n", inventory->binary_count);
    printf("unary_count=%zu\n", inventory->unary_count);
    printf("parse_error_count=%zu\n", inventory->parse_error_count);
}

TyStmtInventory ty_statement_inventory(const TyTokenList *tokens, const TyProgram *program) {
    TyStmtInventory inv;
    memset(&inv, 0, sizeof(inv));
    if (!tokens || !program) return inv;
    TyStmtList statements;
    if (ty_parse_statement_list(tokens, program, &statements) != 0) {
        inv.unknown_count++;
        return inv;
    }
    for (size_t i = 0; i < statements.len; i++) {
        statement_inventory_add(&inv, statements.items[i].kind);
        if (statements.items[i].depth > inv.max_block_depth) inv.max_block_depth = statements.items[i].depth;
    }
    ty_stmt_list_free(&statements);
    return inv;
}

void ty_statement_inventory_print(const TyStmtInventory *inventory, const char *path) {
    if (!inventory) return;
    printf("source=%s\n", path ? path : "<unknown>");
    printf("statement_count=%zu\n", inventory->statement_count);
    printf("assign_count=%zu\n", inventory->assign_count);
    printf("expr_count=%zu\n", inventory->expr_count);
    printf("return_count=%zu\n", inventory->return_count);
    printf("raise_count=%zu\n", inventory->raise_count);
    printf("if_count=%zu\n", inventory->if_count);
    printf("elif_count=%zu\n", inventory->elif_count);
    printf("else_count=%zu\n", inventory->else_count);
    printf("while_count=%zu\n", inventory->while_count);
    printf("for_count=%zu\n", inventory->for_count);
    printf("with_count=%zu\n", inventory->with_count);
    printf("class_count=%zu\n", inventory->class_count);
    printf("break_count=%zu\n", inventory->break_count);
    printf("continue_count=%zu\n", inventory->continue_count);
    printf("unknown_count=%zu\n", inventory->unknown_count);
    printf("max_block_depth=%zu\n", inventory->max_block_depth);
}

void ty_statement_list_summary_print(const TyStmtList *statements, const TyProgram *program, const char *path) {
    if (!statements) return;
    size_t block_stmt_count = 0;
    for (size_t i = 0; i < statements->len; i++) {
        if (statements->items[i].body.token_end > statements->items[i].body.token_start) block_stmt_count++;
    }
    printf("source=%s\n", path ? path : "<unknown>");
    printf("statement_node_count=%zu\n", statements->len);
    printf("block_statement_count=%zu\n", block_stmt_count);
    if (statements->len > 0 && program) {
        const TyStmt *first = &statements->items[0];
        const TyStmt *last = &statements->items[statements->len - 1];
        const char *first_fn = first->function_index < program->function_count ? program->functions[first->function_index].name.data : "<unknown>";
        const char *last_fn = last->function_index < program->function_count ? program->functions[last->function_index].name.data : "<unknown>";
        printf("first_statement=%s/%d@%zu:%zu\n", first_fn, (int)first->kind, first->line, first->column);
        printf("last_statement=%s/%d@%zu:%zu\n", last_fn, (int)last->kind, last->line, last->column);
    }
    const char *debug = getenv("TYRIONC_DUMP_STMTS");
    if (debug && strcmp(debug, "1") == 0 && program) {
        for (size_t i = 0; i < statements->len; i++) {
            const TyStmt *stmt = &statements->items[i];
            const char *fn = stmt->function_index < program->function_count ? program->functions[stmt->function_index].name.data : "<top>";
            printf("stmt[%zu]=fn:%s kind:%d depth:%zu line:%zu col:%zu tok:%zu-%zu body:%zu-%zu\n",
                   i, fn, (int)stmt->kind, stmt->depth, stmt->line, stmt->column,
                   stmt->token_start, stmt->token_end, stmt->body.token_start, stmt->body.token_end);
        }
    }
}
