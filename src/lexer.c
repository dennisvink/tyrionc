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

typedef struct IndentStack {
    int values[256];
    size_t len;
} IndentStack;

static int token_push(TyTokenList *list, TyToken token) {
    if (list->len == list->cap) {
        size_t next = list->cap == 0 ? 256 : list->cap * 2;
        TyToken *items = (TyToken *)realloc(list->items, next * sizeof(TyToken));
        if (!items) return -1;
        list->items = items;
        list->cap = next;
    }
    list->items[list->len++] = token;
    return 0;
}

static TyToken make_token(TyTokenKind kind, const char *start, size_t len, size_t line, size_t column) {
    TyToken token;
    token.kind = kind;
    token.lexeme = start;
    token.len = len;
    token.line = line;
    token.column = column;
    return token;
}

static bool ident_start(unsigned char ch) {
    return ch == '_' || isalpha(ch);
}

static bool ident_continue(unsigned char ch) {
    return ch == '_' || isalnum(ch);
}

static TyTokenKind keyword_kind(const char *start, size_t len) {
#define KW(text, kind) if (len == sizeof(text) - 1u && memcmp(start, text, len) == 0) return kind
    KW("def", TY_TOKEN_KW_DEF);
    KW("del", TY_TOKEN_KW_DEL);
    KW("class", TY_TOKEN_KW_CLASS);
    KW("if", TY_TOKEN_KW_IF);
    KW("elif", TY_TOKEN_KW_ELIF);
    KW("else", TY_TOKEN_KW_ELSE);
    KW("while", TY_TOKEN_KW_WHILE);
    KW("for", TY_TOKEN_KW_FOR);
    KW("in", TY_TOKEN_KW_IN);
    KW("return", TY_TOKEN_KW_RETURN);
    KW("raise", TY_TOKEN_KW_RAISE);
    KW("try", TY_TOKEN_KW_TRY);
    KW("except", TY_TOKEN_KW_EXCEPT);
    KW("finally", TY_TOKEN_KW_FINALLY);
    KW("with", TY_TOKEN_KW_WITH);
    KW("as", TY_TOKEN_KW_AS);
    KW("and", TY_TOKEN_KW_AND);
    KW("or", TY_TOKEN_KW_OR);
    KW("not", TY_TOKEN_KW_NOT);
    KW("true", TY_TOKEN_KW_TRUE);
    KW("false", TY_TOKEN_KW_FALSE);
    KW("none", TY_TOKEN_KW_NONE);
    KW("True", TY_TOKEN_KW_TRUE);
    KW("False", TY_TOKEN_KW_FALSE);
    KW("None", TY_TOKEN_KW_NONE);
    KW("break", TY_TOKEN_KW_BREAK);
    KW("continue", TY_TOKEN_KW_CONTINUE);
    KW("unless", TY_TOKEN_KW_UNLESS);
    KW("lambda", TY_TOKEN_KW_LAMBDA);
    KW("yield", TY_TOKEN_KW_YIELD);
#undef KW
    return TY_TOKEN_IDENTIFIER;
}

const char *ty_token_kind_name(TyTokenKind kind) {
    switch (kind) {
        case TY_TOKEN_EOF: return "EOF";
        case TY_TOKEN_NEWLINE: return "NEWLINE";
        case TY_TOKEN_INDENT: return "INDENT";
        case TY_TOKEN_DEDENT: return "DEDENT";
        case TY_TOKEN_IDENTIFIER: return "IDENTIFIER";
        case TY_TOKEN_INT: return "INT";
        case TY_TOKEN_FLOAT: return "FLOAT";
        case TY_TOKEN_STRING: return "STRING";
        case TY_TOKEN_LPAREN: return "LPAREN";
        case TY_TOKEN_RPAREN: return "RPAREN";
        case TY_TOKEN_LBRACE: return "LBRACE";
        case TY_TOKEN_RBRACE: return "RBRACE";
        case TY_TOKEN_LBRACKET: return "LBRACKET";
        case TY_TOKEN_RBRACKET: return "RBRACKET";
        case TY_TOKEN_COMMA: return "COMMA";
        case TY_TOKEN_COLON: return "COLON";
        case TY_TOKEN_DOT: return "DOT";
        case TY_TOKEN_PLUS: return "PLUS";
        case TY_TOKEN_MINUS: return "MINUS";
        case TY_TOKEN_STAR: return "STAR";
        case TY_TOKEN_SLASH: return "SLASH";
        case TY_TOKEN_FLOOR: return "FLOOR";
        case TY_TOKEN_PERCENT: return "PERCENT";
        case TY_TOKEN_PLUSEQ: return "PLUSEQ";
        case TY_TOKEN_FLOOREQ: return "FLOOREQ";
        case TY_TOKEN_POW: return "POW";
        case TY_TOKEN_POWEQ: return "POWEQ";
        case TY_TOKEN_AMP: return "AMP";
        case TY_TOKEN_CARET: return "CARET";
        case TY_TOKEN_TILDE: return "TILDE";
        case TY_TOKEN_LSHIFT: return "LSHIFT";
        case TY_TOKEN_RSHIFT: return "RSHIFT";
        case TY_TOKEN_AMPEQ: return "AMPEQ";
        case TY_TOKEN_CARETEQ: return "CARETEQ";
        case TY_TOKEN_LSHIFTEQ: return "LSHIFTEQ";
        case TY_TOKEN_RSHIFTEQ: return "RSHIFTEQ";
        case TY_TOKEN_PIPE: return "PIPE";
        case TY_TOKEN_PIPEEQ: return "PIPEEQ";
        case TY_TOKEN_EQ: return "EQ";
        case TY_TOKEN_EQEQ: return "EQEQ";
        case TY_TOKEN_NE: return "NE";
        case TY_TOKEN_LT: return "LT";
        case TY_TOKEN_LE: return "LE";
        case TY_TOKEN_GT: return "GT";
        case TY_TOKEN_GE: return "GE";
        case TY_TOKEN_KW_DEF: return "KW_DEF";
        case TY_TOKEN_KW_DEL: return "KW_DEL";
        case TY_TOKEN_KW_CLASS: return "KW_CLASS";
        case TY_TOKEN_KW_IF: return "KW_IF";
        case TY_TOKEN_KW_ELIF: return "KW_ELIF";
        case TY_TOKEN_KW_ELSE: return "KW_ELSE";
        case TY_TOKEN_KW_WHILE: return "KW_WHILE";
        case TY_TOKEN_KW_FOR: return "KW_FOR";
        case TY_TOKEN_KW_IN: return "KW_IN";
        case TY_TOKEN_KW_RETURN: return "KW_RETURN";
        case TY_TOKEN_KW_RAISE: return "KW_RAISE";
        case TY_TOKEN_KW_TRY: return "KW_TRY";
        case TY_TOKEN_KW_EXCEPT: return "KW_EXCEPT";
        case TY_TOKEN_KW_FINALLY: return "KW_FINALLY";
        case TY_TOKEN_KW_WITH: return "KW_WITH";
        case TY_TOKEN_KW_AS: return "KW_AS";
        case TY_TOKEN_KW_AND: return "KW_AND";
        case TY_TOKEN_KW_OR: return "KW_OR";
        case TY_TOKEN_KW_NOT: return "KW_NOT";
        case TY_TOKEN_KW_TRUE: return "KW_TRUE";
        case TY_TOKEN_KW_FALSE: return "KW_FALSE";
        case TY_TOKEN_KW_NONE: return "KW_NONE";
        case TY_TOKEN_KW_BREAK: return "KW_BREAK";
        case TY_TOKEN_KW_CONTINUE: return "KW_CONTINUE";
        case TY_TOKEN_KW_UNLESS: return "KW_UNLESS";
        case TY_TOKEN_KW_LAMBDA: return "KW_LAMBDA";
        case TY_TOKEN_KW_YIELD: return "KW_YIELD";
        case TY_TOKEN_UNKNOWN: return "UNKNOWN";
    }
    return "UNKNOWN";
}

static int emit_indent_delta(TyTokenList *out, IndentStack *stack, int indent, size_t line) {
    int current = stack->values[stack->len - 1];
    if (indent > current) {
        if (stack->len >= sizeof(stack->values) / sizeof(stack->values[0])) return -1;
        stack->values[stack->len++] = indent;
        return token_push(out, make_token(TY_TOKEN_INDENT, NULL, 0, line, 1));
    }
    while (indent < current) {
        if (stack->len <= 1) return -1;
        stack->len--;
        current = stack->values[stack->len - 1];
        if (token_push(out, make_token(TY_TOKEN_DEDENT, NULL, 0, line, 1)) != 0) return -1;
    }
    return indent == current ? 0 : -1;
}

int ty_lex_source(const TySource *source, TyTokenList *out) {
    if (!source || !source->text || !out) return -1;
    memset(out, 0, sizeof(*out));
    IndentStack indents;
    indents.values[0] = 0;
    indents.len = 1;

    const char *p = source->text;
    const char *end = source->text + source->len;
    size_t line = 1;
    size_t column = 1;
    bool at_line_start = true;

    while (p < end) {
        if (at_line_start) {
            const char *scan = p;
            int indent = 0;
            while (scan < end && (*scan == ' ' || *scan == '\t' || *scan == '\r')) {
                indent += (*scan == '\t') ? 4 : 1;
                scan++;
            }
            if (scan >= end) break;
            if (*scan == '\n') {
                p = scan + 1;
                line++;
                column = 1;
                continue;
            }
            if (*scan == '#') {
                bool module_source_marker = (size_t)(end - scan) >= 16u &&
                                            memcmp(scan, "# module-source:", 16u) == 0;
                while (scan < end && *scan != '\n') scan++;
                if (scan < end) scan++;
                p = scan;
                if (module_source_marker) {
                    line = 1;
                } else {
                    line++;
                }
                column = 1;
                continue;
            }
            if (emit_indent_delta(out, &indents, indent, line) != 0) return -1;
            column = (size_t)indent + 1u;
            p = scan;
            at_line_start = false;
        }

        unsigned char ch = (unsigned char)*p;
        if (ch == ' ' || ch == '\t' || ch == '\r') {
            p++;
            column++;
            continue;
        }
        if (ch == '#') {
            while (p < end && *p != '\n') {
                p++;
                column++;
            }
            continue;
        }
        if (ch == '\n') {
            if (token_push(out, make_token(TY_TOKEN_NEWLINE, p, 1, line, column)) != 0) return -1;
            p++;
            line++;
            column = 1;
            at_line_start = true;
            continue;
        }
        if (ident_start(ch)) {
            const char *start = p;
            size_t start_col = column;
            while (p < end && ident_continue((unsigned char)*p)) {
                p++;
                column++;
            }
            TyTokenKind kind = keyword_kind(start, (size_t)(p - start));
            if (token_push(out, make_token(kind, start, (size_t)(p - start), line, start_col)) != 0) return -1;
            continue;
        }
        if (isdigit(ch)) {
            const char *start = p;
            size_t start_col = column;
            while (p < end && (isdigit((unsigned char)*p) || *p == '_')) {
                p++;
                column++;
            }
            TyTokenKind number_kind = TY_TOKEN_INT;
            if (p + 1 < end && *p == '.' && isdigit((unsigned char)p[1])) {
                number_kind = TY_TOKEN_FLOAT;
                p++;
                column++;
                while (p < end && (isdigit((unsigned char)*p) || *p == '_')) {
                    p++;
                    column++;
                }
            }
            if (token_push(out, make_token(number_kind, start, (size_t)(p - start), line, start_col)) != 0) return -1;
            continue;
        }
        if (ch == '"' || ch == '\'') {
            unsigned char quote = ch;
            const char *start = p;
            size_t start_col = column;
            p++;
            column++;
            bool escaped = false;
            while (p < end) {
                unsigned char c = (unsigned char)*p;
                p++;
                column++;
                if (escaped) {
                    escaped = false;
                } else if (c == '\\') {
                    escaped = true;
                } else if (c == quote) {
                    break;
                } else if (c == '\n') {
                    line++;
                    column = 1;
                }
            }
            if (token_push(out, make_token(TY_TOKEN_STRING, start, (size_t)(p - start), line, start_col)) != 0) return -1;
            continue;
        }

        TyTokenKind kind = TY_TOKEN_UNKNOWN;
        size_t len = 1;
        if (p + 1 < end) {
            if (p[0] == '=' && p[1] == '=') { kind = TY_TOKEN_EQEQ; len = 2; }
            else if (p[0] == '!' && p[1] == '=') { kind = TY_TOKEN_NE; len = 2; }
            else if (p[0] == '<' && p[1] == '=') { kind = TY_TOKEN_LE; len = 2; }
            else if (p[0] == '>' && p[1] == '=') { kind = TY_TOKEN_GE; len = 2; }
            else if (p[0] == '+' && p[1] == '=') { kind = TY_TOKEN_PLUSEQ; len = 2; }
            else if (p[0] == '|' && p[1] == '=') { kind = TY_TOKEN_PIPEEQ; len = 2; }
            else if (p[0] == '/' && p[1] == '/' && p[2] == '=') { kind = TY_TOKEN_FLOOREQ; len = 3; }
            else if (p[0] == '/' && p[1] == '/') { kind = TY_TOKEN_FLOOR; len = 2; }
            else if (p[0] == '/' && p[1] == '=') { kind = TY_TOKEN_FLOOREQ; len = 2; }
            else if (p[0] == '*' && p[1] == '*' && p[2] == '=') { kind = TY_TOKEN_POWEQ; len = 3; }
            else if (p[0] == '*' && p[1] == '*') { kind = TY_TOKEN_POW; len = 2; }
            else if (p[0] == '&' && p[1] == '=') { kind = TY_TOKEN_AMPEQ; len = 2; }
            else if (p[0] == '^' && p[1] == '=') { kind = TY_TOKEN_CARETEQ; len = 2; }
            else if (p[0] == '<' && p[1] == '<' && p[2] == '=') { kind = TY_TOKEN_LSHIFTEQ; len = 3; }
            else if (p[0] == '>' && p[1] == '>' && p[2] == '=') { kind = TY_TOKEN_RSHIFTEQ; len = 3; }
            else if (p[0] == '<' && p[1] == '<') { kind = TY_TOKEN_LSHIFT; len = 2; }
            else if (p[0] == '>' && p[1] == '>') { kind = TY_TOKEN_RSHIFT; len = 2; }
        }
        if (kind == TY_TOKEN_UNKNOWN) {
            switch (ch) {
                case '(': kind = TY_TOKEN_LPAREN; break;
                case ')': kind = TY_TOKEN_RPAREN; break;
                case '{': kind = TY_TOKEN_LBRACE; break;
                case '}': kind = TY_TOKEN_RBRACE; break;
                case '[': kind = TY_TOKEN_LBRACKET; break;
                case ']': kind = TY_TOKEN_RBRACKET; break;
                case ',': kind = TY_TOKEN_COMMA; break;
                case ':': kind = TY_TOKEN_COLON; break;
                case '.': kind = TY_TOKEN_DOT; break;
                case '+': kind = TY_TOKEN_PLUS; break;
                case '|': kind = TY_TOKEN_PIPE; break;
                case '&': kind = TY_TOKEN_AMP; break;
                case '^': kind = TY_TOKEN_CARET; break;
                case '~': kind = TY_TOKEN_TILDE; break;
                case '-': kind = TY_TOKEN_MINUS; break;
                case '*': kind = TY_TOKEN_STAR; break;
                case '/': kind = TY_TOKEN_SLASH; break;
                case '%': kind = TY_TOKEN_PERCENT; break;
                case '=': kind = TY_TOKEN_EQ; break;
                case '<': kind = TY_TOKEN_LT; break;
                case '>': kind = TY_TOKEN_GT; break;
                default: kind = TY_TOKEN_UNKNOWN; break;
            }
        }
        if (token_push(out, make_token(kind, p, len, line, column)) != 0) return -1;
        p += len;
        column += len;
    }

    while (indents.len > 1) {
        indents.len--;
        if (token_push(out, make_token(TY_TOKEN_DEDENT, NULL, 0, line, 1)) != 0) return -1;
    }
    if (token_push(out, make_token(TY_TOKEN_EOF, NULL, 0, line, column)) != 0) return -1;
    return 0;
}

void ty_token_list_free(TyTokenList *tokens) {
    if (!tokens) return;
    free(tokens->items);
    tokens->items = NULL;
    tokens->len = 0;
    tokens->cap = 0;
}

void ty_token_print(const TyToken *token) {
    if (!token) return;
    printf("%zu:%zu\t%s", token->line, token->column, ty_token_kind_name(token->kind));
    if (token->lexeme && token->len > 0) {
        printf("\t%.*s", (int)token->len, token->lexeme);
    }
    printf("\n");
}

TyTokenInventory ty_token_inventory(const TyTokenList *tokens) {
    TyTokenInventory inv;
    memset(&inv, 0, sizeof(inv));
    if (!tokens) return inv;
    inv.token_count = tokens->len;
    for (size_t i = 0; i < tokens->len; i++) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_IDENTIFIER) inv.identifier_count++;
        else if (kind == TY_TOKEN_STRING) inv.string_count++;
        else if (kind == TY_TOKEN_INT || kind == TY_TOKEN_FLOAT) inv.int_count++;
        else if (kind == TY_TOKEN_INDENT) inv.indent_count++;
        else if (kind == TY_TOKEN_DEDENT) inv.dedent_count++;
        else if (kind >= TY_TOKEN_KW_DEF && kind <= TY_TOKEN_KW_YIELD) inv.keyword_count++;
        else if (kind == TY_TOKEN_UNKNOWN) inv.unknown_count++;
    }
    return inv;
}

void ty_token_inventory_print(const TyTokenInventory *inventory, const char *path) {
    if (!inventory) return;
    printf("source=%s\n", path ? path : "<unknown>");
    printf("token_count=%zu\n", inventory->token_count);
    printf("identifier_count=%zu\n", inventory->identifier_count);
    printf("keyword_count=%zu\n", inventory->keyword_count);
    printf("string_count=%zu\n", inventory->string_count);
    printf("int_count=%zu\n", inventory->int_count);
    printf("indent_count=%zu\n", inventory->indent_count);
    printf("dedent_count=%zu\n", inventory->dedent_count);
    printf("unknown_count=%zu\n", inventory->unknown_count);
}
