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
#include <math.h>
#include <time.h>
#include <errno.h>
#include <netdb.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>

static _Thread_local bool g_has_last_raise = false;
static _Thread_local TyValue g_last_raise;

static bool value_equal_shallow(const TyValue *left, const TyValue *right);
static bool ast_value_is_canonical(const TyValue *value, size_t depth);
static void pending_raise_set(TyEvalContext *context, TyValue value);
static bool pending_raise_take(TyEvalContext *context, TyValue *out);

static TyString value_string_span(const TyValue *value) {
    TyString span = {0};
    if (value && value->kind == TY_VALUE_STRING && value->as.s) {
        span.data = value->as.s->data;
        span.len = value->as.s->len;
    }
    return span;
}

static void pending_eval_failure(TyEvalContext *context, const char *phase, const char *name, size_t index) {
    if (context && context->has_pending_raise) return;
    char diagnostic[512];
    snprintf(
        diagnostic,
        sizeof(diagnostic),
        "compiler evaluation failed phase=%s;function=%s;index=%zu;context=%s",
        phase ? phase : "unknown",
        name ? name : "<unknown>",
        index,
        context && context->function_name ? context->function_name : "<unknown>"
    );
    pending_raise_set(context, ty_string_value(ty_string_from_cstr(diagnostic)));
}

static void value_read_from_owner(const TyValue *value, TyValue *out) {
    *out = ty_value_retain(value);
}

static int frame_set_iteration_value(TyFrame *frame, const char *name, const TyValue *value) {
    TyValue retained = ty_value_retain(value);
    if (value->kind != TY_VALUE_NONE && retained.kind == TY_VALUE_NONE) return -1;
    return ty_frame_set_local(frame, name, retained);
}

static int execute_function_with_bound_args(TyEvalContext *context, const char *name, TyValue *args, const bool *supplied, size_t argc, TyValue *out);
static int execute_function_with_args(TyEvalContext *context, const char *name, TyValue *args, size_t argc, TyValue *out) {
    return execute_function_with_bound_args(context, name, args, NULL, argc, out);
}

static int eval_call_argument(const TyExpr *expr, TyFrame *frame, TyValue *out, bool *owned) {
    if (!expr || !out || !owned) return -1;
    if (expr->kind == TY_EXPR_VAR) {
        const TyValue *value = ty_frame_lookup_const(frame, expr->text.data);
        if (!value) return -1;
        *out = ty_value_retain(value);
        if (value->kind != TY_VALUE_NONE && out->kind == TY_VALUE_NONE) return -1;
        *owned = true;
        return 0;
    }
    if (ty_eval_expr(expr, frame, out) != 0) return -1;
    *owned = true;
    return 0;
}

static void free_call_arguments(TyValue *args, const bool *owned, size_t argc) {
    if (!args) return;
    for (size_t i = 0; i < argc; i++) {
        if (!owned || owned[i]) ty_value_free(&args[i]);
    }
}

/* Grow the expanded positional-argument arrays without reallocating either
 * array in place.  Keeping the old allocations alive until both replacement
 * allocations succeed avoids GCC's -Wuse-after-free diagnostic on the error
 * path (and, more importantly, makes a partial allocation failure safe). */
static int grow_call_arguments(TyValue **args, bool **owned, size_t old_cap, size_t new_cap) {
    if (!args || !owned || new_cap <= old_cap) return -1;
    TyValue *next_args = (TyValue *)calloc(new_cap, sizeof(TyValue));
    bool *next_owned = (bool *)calloc(new_cap, sizeof(bool));
    if (!next_args || !next_owned) {
        free(next_args);
        free(next_owned);
        return -1;
    }
    if (*args && old_cap > 0) memcpy(next_args, *args, old_cap * sizeof(TyValue));
    if (*owned && old_cap > 0) memcpy(next_owned, *owned, old_cap * sizeof(bool));
    free(*args);
    free(*owned);
    *args = next_args;
    *owned = next_owned;
    return 0;
}

static bool object_class_is(const TyValue *value, const char *class_name);
static bool range_value_is(const TyValue *value);
static bool range_value_field(const TyValue *value, const char *name, int64_t *out);

static TyString value_to_string(const TyValue *value) {
    if (!value) return ty_string_from_cstr("none");
    char buf[64];
    switch (value->kind) {
        case TY_VALUE_NONE: return ty_string_from_cstr("none");
        case TY_VALUE_BOOL: return ty_string_from_cstr(value->as.b ? "True" : "False");
        case TY_VALUE_INT:
            snprintf(buf, sizeof(buf), "%lld", (long long)value->as.i);
            return ty_string_from_cstr(buf);
        case TY_VALUE_FLOAT:
            snprintf(buf, sizeof(buf), "%.15g", value->as.f);
            return ty_string_from_cstr(buf);
        case TY_VALUE_STRING: return ty_string_copy(value->as.s->data, value->as.s->len);
        case TY_VALUE_RANGE:
            snprintf(buf, sizeof(buf), "range(%lld, %lld, %lld)", (long long)value->as.range.start, (long long)value->as.range.stop, (long long)value->as.range.step);
            return ty_string_from_cstr(buf);
        case TY_VALUE_LIST: {
            TyString out = ty_string_from_cstr("[");
            for (size_t i = 0; i < value->as.list->len; i++) {
                TyString item = value_to_string(&value->as.list->items[i]);
                size_t extra = item.len + (i == 0 ? 0 : 2) + 2;
                char *buf = (char *)realloc(out.data, out.len + extra + 1u);
                if (!buf) {
                    ty_string_free(&out);
                    ty_string_free(&item);
                    return ty_string_from_cstr("[list]");
                }
                out.data = buf;
                if (i != 0) {
                    out.data[out.len++] = ',';
                    out.data[out.len++] = ' ';
                }
                memcpy(out.data + out.len, item.data, item.len);
                out.len += item.len;
                out.data[out.len] = '\0';
                ty_string_free(&item);
            }
            char *buf = (char *)realloc(out.data, out.len + 2u);
            if (!buf) return out;
            out.data = buf;
            out.data[out.len++] = ']';
            out.data[out.len] = '\0';
            return out;
        }
        case TY_VALUE_DICT:
        case TY_VALUE_AST_RECORD: {
            TyString out = ty_string_from_cstr("{");
            for (size_t i = 0; i < value->as.dict->len; i++) {
                TyString item = value_to_string(value->as.dict->items[i].value);
                size_t extra = value->as.dict->items[i].key.len + item.len + (i == 0 ? 0 : 2) + 4;
                char *buf = (char *)realloc(out.data, out.len + extra + 1u);
                if (!buf) {
                    ty_string_free(&out);
                    ty_string_free(&item);
                    return ty_string_from_cstr("{dict}");
                }
                out.data = buf;
                if (i != 0) {
                    out.data[out.len++] = ',';
                    out.data[out.len++] = ' ';
                }
                out.data[out.len++] = '\'';
                memcpy(out.data + out.len, value->as.dict->items[i].key.data, value->as.dict->items[i].key.len);
                out.len += value->as.dict->items[i].key.len;
                out.data[out.len++] = '\'';
                out.data[out.len++] = ':';
                out.data[out.len++] = ' ';
                memcpy(out.data + out.len, item.data, item.len);
                out.len += item.len;
                out.data[out.len] = '\0';
                ty_string_free(&item);
            }
            char *buf = (char *)realloc(out.data, out.len + 2u);
            if (!buf) return out;
            out.data = buf;
            out.data[out.len++] = '}';
            out.data[out.len] = '\0';
            return out;
        }
        case TY_VALUE_FILE: return ty_string_copy(value->as.file.path.data, value->as.file.path.len);
        case TY_VALUE_LAMBDA: return ty_string_from_cstr("<lambda>");
        case TY_VALUE_EXT: return ty_string_from_cstr("<extension>");
        case TY_VALUE_WRITER: return ty_string_from_cstr("<writer>");
        case TY_VALUE_AST_BUILDER: return ty_string_from_cstr("<ast-builder>");
        case TY_VALUE_TOKEN_RECORD: return ty_string_from_cstr("<token-record>");
        case TY_VALUE_OBJECT: {
            TyString prefix = ty_string_from_cstr("<");
            TyString suffix = ty_string_from_cstr(" object>");
            TyString cls = value->as.object ? ty_string_copy(value->as.object->class_name.data, value->as.object->class_name.len) : ty_string_from_cstr("object");
            char *data = (char *)malloc(prefix.len + cls.len + suffix.len + 1u);
            if (!data) {
                ty_string_free(&prefix);
                ty_string_free(&cls);
                ty_string_free(&suffix);
                return ty_string_from_cstr("<object>");
            }
            memcpy(data, prefix.data, prefix.len);
            memcpy(data + prefix.len, cls.data, cls.len);
            memcpy(data + prefix.len + cls.len, suffix.data, suffix.len);
            data[prefix.len + cls.len + suffix.len] = '\0';
            TyString out;
            out.data = data;
            out.len = prefix.len + cls.len + suffix.len;
            ty_string_free(&prefix);
            ty_string_free(&cls);
            ty_string_free(&suffix);
            return out;
        }
    }
    return ty_string_from_cstr("none");
}

static const char *ty_value_type_name(const TyValue *value) {
    if (!value) return "NoneType";
    switch (value->kind) {
        case TY_VALUE_NONE: return "NoneType";
        case TY_VALUE_BOOL: return "bool";
        case TY_VALUE_INT: return "int";
        case TY_VALUE_FLOAT: return "float";
        case TY_VALUE_STRING: return "str";
        case TY_VALUE_LIST: return "list";
        case TY_VALUE_RANGE: return "range";
        case TY_VALUE_DICT: return "dict";
        case TY_VALUE_FILE: return "TextIOWrapper";
        case TY_VALUE_LAMBDA: return "function";
        case TY_VALUE_OBJECT: return "object";
        case TY_VALUE_EXT: return "extension";
        case TY_VALUE_WRITER: return "writer";
        case TY_VALUE_AST_BUILDER: return "ast-builder";
        case TY_VALUE_TOKEN_RECORD: return "token";
        case TY_VALUE_AST_RECORD: return "record";
    }
    return "object";
}

static bool value_is_number(const TyValue *value) {
    return value && (value->kind == TY_VALUE_INT || value->kind == TY_VALUE_FLOAT || value->kind == TY_VALUE_BOOL);
}

static double value_as_double(const TyValue *value) {
    if (value->kind == TY_VALUE_BOOL) return value->as.b ? 1.0 : 0.0;
    return value->kind == TY_VALUE_FLOAT ? value->as.f : (double)value->as.i;
}

static int eval_binary(TyEvalContext *context, TyTokenKind op, TyValue left, TyValue right, TyValue *out) {
    if (op == TY_TOKEN_KW_AND || op == TY_TOKEN_KW_OR) {
        bool l = ty_value_truthy(&left);
        bool r = ty_value_truthy(&right);
        *out = ty_bool(op == TY_TOKEN_KW_AND ? (l && r) : (l || r));
        ty_value_free(&left);
        ty_value_free(&right);
        return 0;
    }

    if (op == TY_TOKEN_PLUS && left.kind == TY_VALUE_WRITER) {
        TyString text = value_to_string(&right);
        ty_value_free(&right);
        if (!text.data || ty_writer_append(&left, text) != 0) {
            ty_string_free(&text);
            ty_value_free(&left);
            return -1;
        }
        ty_string_free(&text);
        *out = left;
        return 0;
    }

    if (op == TY_TOKEN_PLUS && (left.kind == TY_VALUE_STRING || right.kind == TY_VALUE_STRING)) {
        TyString ls = value_to_string(&left);
        TyString rs = value_to_string(&right);
        char *buf = (char *)malloc(ls.len + rs.len + 1u);
        if (!buf) {
            ty_string_free(&ls);
            ty_string_free(&rs);
            ty_value_free(&left);
            ty_value_free(&right);
            return -1;
        }
        memcpy(buf, ls.data, ls.len);
        memcpy(buf + ls.len, rs.data, rs.len);
        buf[ls.len + rs.len] = '\0';
        TyString joined;
        joined.data = buf;
        joined.len = ls.len + rs.len;
        *out = ty_string_value(joined);
        ty_string_free(&ls);
        ty_string_free(&rs);
        ty_value_free(&left);
        ty_value_free(&right);
        return 0;
    }

    if (op == TY_TOKEN_KW_IN) {
        bool found = false;
        if (right.kind == TY_VALUE_DICT || right.kind == TY_VALUE_AST_RECORD) {
            TyString key = value_to_string(&left);
            found = key.data && ty_dict_get_const(&right, key.data) != NULL;
            ty_string_free(&key);
        } else if (right.kind == TY_VALUE_LIST) {
            for (size_t i = 0; i < right.as.list->len && !found; i++) {
                found = value_equal_shallow(&left, &right.as.list->items[i]);
            }
        } else if (right.kind == TY_VALUE_STRING) {
            TyString needle = value_to_string(&left);
            found = needle.data && ty_string_contains(value_string_span(&right), needle);
            ty_string_free(&needle);
        } else {
            char diagnostic[192];
            snprintf(
                diagnostic,
                sizeof(diagnostic),
                "membership requires a dictionary, list, or string; got left=%s right=%s in %s",
                ty_value_type_name(&left),
                ty_value_type_name(&right),
                "<expression>"
            );
            pending_raise_set(context, ty_string_value(ty_string_from_cstr(diagnostic)));
            ty_value_free(&left);
            ty_value_free(&right);
            return -1;
        }
        *out = ty_bool(found);
        ty_value_free(&left);
        ty_value_free(&right);
        return 0;
    }

    if (op == TY_TOKEN_EQEQ || op == TY_TOKEN_NE) {
        bool same = false;
        if (value_is_number(&left) && value_is_number(&right)) same = value_as_double(&left) == value_as_double(&right);
        else {
            TyString ls = value_to_string(&left);
            TyString rs = value_to_string(&right);
            same = ls.len == rs.len && memcmp(ls.data, rs.data, ls.len) == 0;
            ty_string_free(&ls);
            ty_string_free(&rs);
        }
        *out = ty_bool(op == TY_TOKEN_EQEQ ? same : !same);
        ty_value_free(&left);
        ty_value_free(&right);
        return 0;
    }

    if ((op == TY_TOKEN_LT || op == TY_TOKEN_LE || op == TY_TOKEN_GT || op == TY_TOKEN_GE) &&
        (left.kind == TY_VALUE_STRING || right.kind == TY_VALUE_STRING)) {
        TyString ls = value_to_string(&left);
        TyString rs = value_to_string(&right);
        if (!ls.data || !rs.data) {
            ty_string_free(&ls);
            ty_string_free(&rs);
            ty_value_free(&left);
            ty_value_free(&right);
            return -1;
        }
        size_t min_len = ls.len < rs.len ? ls.len : rs.len;
        int cmp = memcmp(ls.data, rs.data, min_len);
        if (cmp == 0) {
            if (ls.len < rs.len) cmp = -1;
            else if (ls.len > rs.len) cmp = 1;
        }
        if (op == TY_TOKEN_LT) *out = ty_bool(cmp < 0);
        else if (op == TY_TOKEN_LE) *out = ty_bool(cmp <= 0);
        else if (op == TY_TOKEN_GT) *out = ty_bool(cmp > 0);
        else *out = ty_bool(cmp >= 0);
        ty_string_free(&ls);
        ty_string_free(&rs);
        ty_value_free(&left);
        ty_value_free(&right);
        return 0;
    }

    if (value_is_number(&left) && value_is_number(&right)) {
        bool use_float = left.kind == TY_VALUE_FLOAT || right.kind == TY_VALUE_FLOAT;
        double lf = value_as_double(&left);
        double rf = value_as_double(&right);
        int64_t li = left.kind == TY_VALUE_INT ? left.as.i : (left.kind == TY_VALUE_BOOL ? (left.as.b ? 1 : 0) : (int64_t)left.as.f);
        int64_t ri = right.kind == TY_VALUE_INT ? right.as.i : (right.kind == TY_VALUE_BOOL ? (right.as.b ? 1 : 0) : (int64_t)right.as.f);
        if (op == TY_TOKEN_POW && ri < 0) use_float = true;
        if (op == TY_TOKEN_PLUS) *out = use_float ? ty_float(lf + rf) : ty_int(li + ri);
        else if (op == TY_TOKEN_MINUS) *out = use_float ? ty_float(lf - rf) : ty_int(li - ri);
        else if (op == TY_TOKEN_STAR) *out = use_float ? ty_float(lf * rf) : ty_int(li * ri);
        else if (op == TY_TOKEN_POW) *out = use_float ? ty_float(pow(lf, rf)) : ty_int((int64_t)pow((double)li, (double)ri));
        else if (op == TY_TOKEN_SLASH) *out = rf == 0.0 ? ty_none() : (use_float ? ty_float(lf / rf) : ty_int(li / ri));
        else if (op == TY_TOKEN_FLOOR) { if (rf == 0.0) *out = ty_none(); else { double q = floor(lf / rf); *out = use_float ? ty_float(q) : ty_int((int64_t)q); } }
        else if (op == TY_TOKEN_PERCENT && !use_float) *out = ri == 0 ? ty_none() : ty_int(li % ri);
        else if (op == TY_TOKEN_AMP && !use_float) *out = ty_int(li & ri);
        else if (op == TY_TOKEN_CARET && !use_float) *out = ty_int(li ^ ri);
        else if (op == TY_TOKEN_PIPE && !use_float) *out = ty_int(li | ri);
        else if (op == TY_TOKEN_LSHIFT && !use_float) *out = ri < 0 || ri >= 63 ? ty_none() : ty_int(li << ri);
        else if (op == TY_TOKEN_RSHIFT && !use_float) *out = ri < 0 || ri >= 63 ? ty_none() : ty_int(li >> ri);
        else if (op == TY_TOKEN_LT) *out = ty_bool(lf < rf);
        else if (op == TY_TOKEN_LE) *out = ty_bool(lf <= rf);
        else if (op == TY_TOKEN_GT) *out = ty_bool(lf > rf);
        else if (op == TY_TOKEN_GE) *out = ty_bool(lf >= rf);
        else {
            ty_value_free(&left);
            ty_value_free(&right);
            return -1;
        }
        ty_value_free(&left);
        ty_value_free(&right);
        return 0;
    }

    /* The language-level | operator also unions dictionaries.  Keep this
       behavior in the bootstrap evaluator now that |= is represented by the
       ordinary binary operator in the AST (rather than a hidden helper call),
       so native lowering can handle numeric bitwise assignments directly. */
    if (op == TY_TOKEN_PIPE && left.kind == TY_VALUE_DICT && right.kind == TY_VALUE_DICT) {
        TyValue result = ty_dict();
        for (size_t pass = 0; pass < 2; pass++) {
            TyValue *source = pass == 0 ? &left : &right;
            for (size_t i = 0; i < source->as.dict->len; i++) {
                TyDictEntry *entry = &source->as.dict->items[i];
                if (ty_dict_set(&result, entry->key.data, ty_value_clone(entry->value)) != 0) {
                    ty_value_free(&left);
                    ty_value_free(&right);
                    ty_value_free(&result);
                    return -1;
                }
            }
        }
        ty_value_free(&left);
        ty_value_free(&right);
        *out = result;
        return 0;
    }

    if (left.kind != TY_VALUE_INT || right.kind != TY_VALUE_INT) {
        ty_value_free(&left);
        ty_value_free(&right);
        return -1;
    }
    int64_t l = left.as.i;
    int64_t r = right.as.i;
    if (op == TY_TOKEN_PLUS) *out = ty_int(l + r);
    else if (op == TY_TOKEN_MINUS) *out = ty_int(l - r);
    else if (op == TY_TOKEN_STAR) *out = ty_int(l * r);
    else if (op == TY_TOKEN_POW) *out = r < 0 ? ty_float(pow((double)l, (double)r)) : ty_int((int64_t)pow((double)l, (double)r));
    else if (op == TY_TOKEN_SLASH) *out = r == 0 ? ty_none() : ty_int(l / r);
    else if (op == TY_TOKEN_PERCENT) *out = r == 0 ? ty_none() : ty_int(l % r);
    else if (op == TY_TOKEN_AMP) *out = ty_int(l & r);
    else if (op == TY_TOKEN_CARET) *out = ty_int(l ^ r);
    else if (op == TY_TOKEN_PIPE) *out = ty_int(l | r);
    else if (op == TY_TOKEN_LSHIFT) *out = r < 0 || r >= 63 ? ty_none() : ty_int(l << r);
    else if (op == TY_TOKEN_RSHIFT) *out = r < 0 || r >= 63 ? ty_none() : ty_int(l >> r);
    else if (op == TY_TOKEN_LT) *out = ty_bool(l < r);
    else if (op == TY_TOKEN_LE) *out = ty_bool(l <= r);
    else if (op == TY_TOKEN_GT) *out = ty_bool(l > r);
    else if (op == TY_TOKEN_GE) *out = ty_bool(l >= r);
    else {
        ty_value_free(&left);
        ty_value_free(&right);
        return -1;
    }
    ty_value_free(&left);
    ty_value_free(&right);
    return 0;
}

static bool expr_var_name_is(const TyExpr *expr, const char *name) {
    return expr && expr->kind == TY_EXPR_VAR && expr->text.data &&
           strlen(name) == expr->text.len && memcmp(expr->text.data, name, expr->text.len) == 0;
}

static bool expr_var_name_copy(const TyExpr *expr, char *out, size_t cap) {
    if (!expr || expr->kind != TY_EXPR_VAR || !expr->text.data || expr->text.len + 1 > cap) return false;
    memcpy(out, expr->text.data, expr->text.len);
    out[expr->text.len] = '\0';
    return true;
}

static bool expr_kind_is_kwarg(const TyExpr *expr) {
    return expr && expr->kind == TY_EXPR_KWARG && expr->text.data;
}

static bool expr_kwarg_name_is(const TyExpr *expr, const char *name) {
    return expr_kind_is_kwarg(expr) && strlen(name) == expr->text.len && memcmp(expr->text.data, name, expr->text.len) == 0;
}

static const TyExpr *call_positional_child(const TyExpr *expr, size_t positional_index) {
    size_t seen = 0;
    for (size_t i = 0; i < expr->children.len; i++) {
        const TyExpr *child = expr->children.items[i];
        if (expr_kind_is_kwarg(child)) continue;
        if (seen == positional_index) return child;
        seen++;
    }
    return NULL;
}

static const TyExpr *call_kwarg_child(const TyExpr *expr, const char *name) {
    for (size_t i = 0; i < expr->children.len; i++) {
        const TyExpr *child = expr->children.items[i];
        if (expr_kwarg_name_is(child, name)) return child->left;
    }
    return NULL;
}

static size_t call_positional_count(const TyExpr *expr) {
    size_t count = 0;
    for (size_t i = 0; i < expr->children.len; i++) {
        if (!expr_kind_is_kwarg(expr->children.items[i])) count++;
    }
    return count;
}

static bool method_name_is(const TyExpr *expr, const char *name) {
    return expr && expr->text.data && strlen(name) == expr->text.len && memcmp(expr->text.data, name, expr->text.len) == 0;
}

static bool token_text_is(const TyToken *token, const char *text) {
    return token && text && token->kind == TY_TOKEN_IDENTIFIER &&
           strlen(text) == token->len && memcmp(token->lexeme, text, token->len) == 0;
}

static bool object_class_is(const TyValue *value, const char *class_name) {
    return value && value->kind == TY_VALUE_OBJECT && value->as.object && value->as.object->class_name.data &&
           strlen(class_name) == value->as.object->class_name.len &&
           memcmp(value->as.object->class_name.data, class_name, value->as.object->class_name.len) == 0;
}

/* Range values use a compact immutable triple in the bootstrap value ABI. */
static bool range_value_is(const TyValue *value) {
    return value && value->kind == TY_VALUE_RANGE;
}

static bool range_value_field(const TyValue *value, const char *name, int64_t *out) {
    if (!range_value_is(value) || !out) return false;
    if (strcmp(name, "start") == 0) *out = value->as.range.start;
    else if (strcmp(name, "stop") == 0) *out = value->as.range.stop;
    else if (strcmp(name, "step") == 0) *out = value->as.range.step;
    else return false;
    return true;
}

static bool range_value_length(const TyValue *value, int64_t *out) {
    int64_t start = 0, stop = 0, step = 0;
    if (!out || !range_value_field(value, "start", &start) ||
        !range_value_field(value, "stop", &stop) || !range_value_field(value, "step", &step) || step == 0) return false;
    if ((step > 0 && start >= stop) || (step < 0 && start <= stop)) {
        *out = 0;
        return true;
    }
    int64_t distance = step > 0 ? stop - start : start - stop;
    int64_t stride = step > 0 ? step : -step;
    *out = (distance + stride - 1) / stride;
    return true;
}

static bool range_value_at(const TyValue *value, int64_t index, TyValue *out) {
    int64_t length = 0, start = 0, step = 0;
    if (!out || !range_value_length(value, &length) || !range_value_field(value, "start", &start) ||
        !range_value_field(value, "step", &step)) return false;
    if (index < 0) index += length;
    if (index < 0 || index >= length) return false;
    *out = ty_int(start + index * step);
    return true;
}

static TyValue range_value_new(int64_t start, int64_t stop, int64_t step) {
    return ty_range(start, stop, step);
}

static bool value_equal_shallow(const TyValue *left, const TyValue *right) {
    if (!left || !right) return false;
    if (left->kind != right->kind) return false;
    switch (left->kind) {
        case TY_VALUE_NONE: return true;
        case TY_VALUE_BOOL: return left->as.b == right->as.b;
        case TY_VALUE_INT: return left->as.i == right->as.i;
        case TY_VALUE_FLOAT: return left->as.f == right->as.f;
        case TY_VALUE_RANGE:
            return left->as.range.start == right->as.range.start &&
                   left->as.range.stop == right->as.range.stop &&
                   left->as.range.step == right->as.range.step;
        case TY_VALUE_STRING:
            return left->as.s->len == right->as.s->len && memcmp(left->as.s->data, right->as.s->data, left->as.s->len) == 0;
        case TY_VALUE_LIST:
        case TY_VALUE_DICT:
        case TY_VALUE_FILE:
        case TY_VALUE_LAMBDA:
        case TY_VALUE_OBJECT:
        case TY_VALUE_EXT:
        case TY_VALUE_WRITER:
        case TY_VALUE_AST_BUILDER:
        case TY_VALUE_TOKEN_RECORD:
        case TY_VALUE_AST_RECORD:
            return false;
    }
    return false;
}

static int write_file_text(TyString path, TyString mode, TyString text) {
    const char *m = (mode.data && strchr(mode.data, 'a')) ? "ab" : "wb";
    FILE *fp = fopen(path.data ? path.data : "", m);
    if (!fp) return -1;
    size_t wrote = text.len == 0 ? 0 : fwrite(text.data, 1, text.len, fp);
    int close_rc = fclose(fp);
    return (wrote == text.len && close_rc == 0) ? 0 : -1;
}

static int write_file_value_text(TyFileValue *file, TyString text, bool flush) {
    if (!file || !file->path.data) return -1;
    if (!file->stream) {
        const char *mode = file->mode.data && strchr(file->mode.data, 'a') ? "ab" : "wb";
        FILE *fp = fopen(file->path.data, mode);
        if (!fp) return -1;
        TyFileStream *stream = (TyFileStream *)calloc(1, sizeof(TyFileStream));
        if (!stream) {
            fclose(fp);
            return -1;
        }
        stream->handle = fp;
        stream->refcount = 1;
        file->stream = stream;
    }
    FILE *fp = (FILE *)file->stream->handle;
    if (!fp || (text.len > 0 && fwrite(text.data, 1, text.len, fp) != text.len)) return -1;
    if (flush && fflush(fp) != 0) return -1;
    return 0;
}

static void pending_compiler_file_failure(TyEvalContext *context, const char *code, const TyString *path) {
    char diagnostic[4096];
    snprintf(
        diagnostic,
        sizeof(diagnostic),
        "compiler-file rejected code=%s;path=%s",
        code ? code : "operation-failed",
        path && path->data ? path->data : ""
    );
    pending_raise_set(context, ty_string_value(ty_string_from_cstr(diagnostic)));
}

static int read_file_text_at(TyFileValue *file, size_t max_len, bool has_max, TyValue *out, size_t *next_offset) {
    if (file->stream && file->stream->handle) {
        FILE *stream = (FILE *)file->stream->handle;
        char *stream_buf = (char *)malloc(max_len + 1u);
        if (!stream_buf) return -1;
        size_t got = max_len == 0 ? 0 : fread(stream_buf, 1, max_len, stream);
        if (got == 0 && ferror(stream)) {
            free(stream_buf);
            return -1;
        }
        stream_buf[got] = '\0';
        TyString stream_value;
        stream_value.data = stream_buf;
        stream_value.len = got;
        *out = ty_string_value(stream_value);
        if (next_offset) *next_offset = file->offset + got;
        return 0;
    }
    FILE *fp = fopen(file->path.data ? file->path.data : "", "rb");
    if (!fp) return -1;
    if (fseek(fp, 0, SEEK_END) != 0) {
        clearerr(fp);
        if (!has_max) {
            fclose(fp);
            return -1;
        }
        TyFileStream *stream = (TyFileStream *)calloc(1, sizeof(TyFileStream));
        if (!stream) {
            fclose(fp);
            return -1;
        }
        stream->handle = fp;
        stream->refcount = 1;
        file->stream = stream;
        char *stream_buf = (char *)malloc(max_len + 1u);
        if (!stream_buf) {
            fclose(fp);
            free(stream);
            file->stream = NULL;
            return -1;
        }
        size_t got = max_len == 0 ? 0 : fread(stream_buf, 1, max_len, fp);
        if (got == 0 && ferror(fp)) {
            free(stream_buf);
            fclose(fp);
            free(stream);
            file->stream = NULL;
            return -1;
        }
        stream_buf[got] = '\0';
        TyString stream_value;
        stream_value.data = stream_buf;
        stream_value.len = got;
        *out = ty_string_value(stream_value);
        if (next_offset) *next_offset = file->offset + got;
        return 0;
    }
    long len = ftell(fp);
    if (len < 0 || fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return -1;
    }
    size_t available = file->offset < (size_t)len ? (size_t)len - file->offset : 0;
    size_t want = has_max && max_len < available ? max_len : available;
    if (fseek(fp, (long)file->offset, SEEK_SET) != 0) {
        fclose(fp);
        return -1;
    }
    char *buf = (char *)malloc(want + 1u);
    if (!buf) {
        fclose(fp);
        return -1;
    }
    size_t got = want == 0 ? 0 : fread(buf, 1, want, fp);
    fclose(fp);
    if (got != want) {
        free(buf);
        return -1;
    }
    buf[got] = '\0';
    TyString s;
    s.data = buf;
    s.len = got;
    *out = ty_string_value(s);
    if (next_offset) *next_offset = file->offset + got;
    return 0;
}

static int64_t normalize_index(int64_t idx, size_t len) {
    if (idx < 0) idx += (int64_t)len;
    return idx;
}

static int append_sequence_item(TyValue *list, TyValue item) {
    return ty_list_append(list, item);
}

static int split_string_value(TyString input, TyString sep, TyValue *out) {
    TyValue list = ty_list();
    if (sep.len == 0) {
        for (size_t i = 0; i < input.len; i++) {
            if (ty_list_append(&list, ty_string_value(ty_string_copy(input.data + i, 1))) != 0) {
                ty_value_free(&list);
                return -1;
            }
        }
        *out = list;
        return 0;
    }
    size_t start = 0;
    while (start <= input.len) {
        size_t pos = start;
        bool found = false;
        while (pos + sep.len <= input.len) {
            if (memcmp(input.data + pos, sep.data, sep.len) == 0) {
                found = true;
                break;
            }
            pos++;
        }
        size_t end = found ? pos : input.len;
        if (ty_list_append(&list, ty_string_value(ty_string_copy(input.data + start, end - start))) != 0) {
            ty_value_free(&list);
            return -1;
        }
        if (!found) break;
        start = pos + sep.len;
    }
    *out = list;
    return 0;
}

static int eval_lambda_key(const TyExpr *lambda, TyFrame *frame, const TyValue *item, TyValue *out) {
    if (!lambda || lambda->kind != TY_EXPR_LAMBDA || !lambda->text.data || !item || !out) return -1;
    TyFrame lambda_frame;
    ty_frame_init(&lambda_frame, frame ? frame->globals : NULL);
    lambda_frame.context = frame ? frame->context : NULL;
    char name[256];
    if (lambda->text.len + 1 > sizeof(name)) {
        ty_frame_free(&lambda_frame);
        return -1;
    }
    memcpy(name, lambda->text.data, lambda->text.len);
    name[lambda->text.len] = '\0';
    if (ty_frame_set_local(&lambda_frame, name, ty_value_retain(item)) != 0) {
        ty_frame_free(&lambda_frame);
        return -1;
    }
    int rc = ty_eval_expr(lambda->left, &lambda_frame, out);
    ty_frame_free(&lambda_frame);
    return rc;
}

static int compare_values(const TyValue *a, const TyValue *b, int *out) {
    if (value_is_number(a) && value_is_number(b)) {
        double av = value_as_double(a);
        double bv = value_as_double(b);
        *out = av < bv ? -1 : (av > bv ? 1 : 0);
        return 0;
    }
    TyString as = value_to_string(a);
    TyString bs = value_to_string(b);
    if (!as.data || !bs.data) {
        ty_string_free(&as);
        ty_string_free(&bs);
        return -1;
    }
    size_t n = as.len < bs.len ? as.len : bs.len;
    int cmp = memcmp(as.data, bs.data, n);
    if (cmp == 0) cmp = as.len < bs.len ? -1 : (as.len > bs.len ? 1 : 0);
    *out = cmp < 0 ? -1 : (cmp > 0 ? 1 : 0);
    ty_string_free(&as);
    ty_string_free(&bs);
    return 0;
}

static int64_t timeout_to_seconds(int64_t timeout_ms) {
    if (timeout_ms <= 0) return 0;
    int64_t seconds = timeout_ms / 1000;
    if (timeout_ms % 1000 != 0) seconds++;
    return seconds <= 0 ? 1 : seconds;
}

static int tcp_connect_host(const char *host, int64_t port, int64_t timeout_ms) {
    if (!host || port <= 0 || port > 65535) return -1;
    char service[32];
    snprintf(service, sizeof(service), "%lld", (long long)port);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_family = AF_UNSPEC;
    struct addrinfo *res = NULL;
    if (getaddrinfo(host, service, &hints, &res) != 0) return -1;
    int fd = -1;
    for (struct addrinfo *ai = res; ai; ai = ai->ai_next) {
        fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) continue;
        int64_t seconds = timeout_to_seconds(timeout_ms);
        if (seconds > 0) {
            struct timeval tv;
            tv.tv_sec = (time_t)seconds;
            tv.tv_usec = 0;
            (void)setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
            (void)setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
        }
        if (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0) break;
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);
    return fd;
}

static int eval_tcp_connect(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue host = ty_none();
    TyValue port = ty_none();
    TyValue timeout = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &host) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &port) != 0 ||
        ty_eval_expr(expr->children.items[2], frame, &timeout) != 0) {
        ty_value_free(&host);
        ty_value_free(&port);
        ty_value_free(&timeout);
        return -1;
    }
    TyString host_text = value_to_string(&host);
    int ok = host_text.data && port.kind == TY_VALUE_INT && timeout.kind == TY_VALUE_INT;
    int fd = ok ? tcp_connect_host(host_text.data, port.as.i, timeout.as.i) : -1;
    ty_string_free(&host_text);
    ty_value_free(&host);
    ty_value_free(&port);
    ty_value_free(&timeout);
    if (fd < 0) return -1;
    *out = ty_int(fd);
    return 0;
}

static int eval_tcp_write(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue handle = ty_none();
    TyValue bytes = ty_none();
    TyValue timeout = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &handle) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &bytes) != 0 ||
        ty_eval_expr(expr->children.items[2], frame, &timeout) != 0) {
        ty_value_free(&handle);
        ty_value_free(&bytes);
        ty_value_free(&timeout);
        return -1;
    }
    if (handle.kind != TY_VALUE_INT || bytes.kind != TY_VALUE_LIST) {
        ty_value_free(&handle);
        ty_value_free(&bytes);
        ty_value_free(&timeout);
        return -1;
    }
    unsigned char *buf = bytes.as.list->len ? (unsigned char *)malloc(bytes.as.list->len) : NULL;
    if (bytes.as.list->len && !buf) {
        ty_value_free(&handle);
        ty_value_free(&bytes);
        ty_value_free(&timeout);
        return -1;
    }
    for (size_t i = 0; i < bytes.as.list->len; i++) {
        if (bytes.as.list->items[i].kind != TY_VALUE_INT || bytes.as.list->items[i].as.i < 0 || bytes.as.list->items[i].as.i > 255) {
            free(buf);
            ty_value_free(&handle);
            ty_value_free(&bytes);
            ty_value_free(&timeout);
            return -1;
        }
        buf[i] = (unsigned char)bytes.as.list->items[i].as.i;
    }
    ssize_t sent = send((int)handle.as.i, buf, bytes.as.list->len, 0);
    free(buf);
    ty_value_free(&handle);
    ty_value_free(&bytes);
    ty_value_free(&timeout);
    if (sent < 0) return -1;
    *out = ty_int((int64_t)sent);
    return 0;
}

static int eval_tcp_read(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue handle = ty_none();
    TyValue count = ty_none();
    TyValue timeout = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &handle) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &count) != 0 ||
        ty_eval_expr(expr->children.items[2], frame, &timeout) != 0) {
        ty_value_free(&handle);
        ty_value_free(&count);
        ty_value_free(&timeout);
        return -1;
    }
    if (handle.kind != TY_VALUE_INT || count.kind != TY_VALUE_INT || count.as.i <= 0) {
        ty_value_free(&handle);
        ty_value_free(&count);
        ty_value_free(&timeout);
        return -1;
    }
    unsigned char *buf = (unsigned char *)malloc((size_t)count.as.i);
    if (!buf) {
        ty_value_free(&handle);
        ty_value_free(&count);
        ty_value_free(&timeout);
        return -1;
    }
    ssize_t got = recv((int)handle.as.i, buf, (size_t)count.as.i, 0);
    TyValue list = ty_list();
    if (got > 0) {
        for (ssize_t i = 0; i < got; i++) {
            if (ty_list_append(&list, ty_int((int64_t)buf[i])) != 0) {
                free(buf);
                ty_value_free(&list);
                ty_value_free(&handle);
                ty_value_free(&count);
                ty_value_free(&timeout);
                return -1;
            }
        }
    }
    free(buf);
    ty_value_free(&handle);
    ty_value_free(&count);
    ty_value_free(&timeout);
    if (got < 0) {
        ty_value_free(&list);
        return -1;
    }
    if (got == 0) {
        ty_value_free(&list);
        *out = ty_none();
    } else {
        *out = list;
    }
    return 0;
}

static int eval_tcp_close(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue handle = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &handle) != 0) return -1;
    if (handle.kind != TY_VALUE_INT) {
        ty_value_free(&handle);
        return -1;
    }
    int rc = close((int)handle.as.i);
    ty_value_free(&handle);
    if (rc != 0) return -1;
    *out = ty_none();
    return 0;
}

static char *read_fd_all_and_close(int fd) {
    if (lseek(fd, 0, SEEK_SET) < 0) {
        close(fd);
        return NULL;
    }
    size_t cap = 256;
    size_t len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) {
        close(fd);
        return NULL;
    }
    for (;;) {
        if (len + 128 + 1 > cap) {
            cap *= 2;
            char *grown = (char *)realloc(buf, cap);
            if (!grown) {
                free(buf);
                close(fd);
                return NULL;
            }
            buf = grown;
        }
        ssize_t got = read(fd, buf + len, cap - len - 1);
        if (got < 0) {
            free(buf);
            close(fd);
            return NULL;
        }
        if (got == 0) break;
        len += (size_t)got;
    }
    close(fd);
    buf[len] = '\0';
    return buf;
}

static int eval_run_tool(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    static char cached_uname_machine[64];
    static char cached_uname_system[64];
    TyValue cmd_value = ty_none();
    TyValue args_value = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &cmd_value) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &args_value) != 0) {
        ty_value_free(&cmd_value);
        ty_value_free(&args_value);
        return -1;
    }
    TyString cmd = value_to_string(&cmd_value);
    ty_value_free(&cmd_value);
    if (!cmd.data || cmd.len == 0 || args_value.kind != TY_VALUE_LIST) {
        ty_string_free(&cmd);
        ty_value_free(&args_value);
        return -1;
    }

    /* Host discovery is queried repeatedly while emitting the self-hosted
     * compiler. Cache the two immutable uname probes in the bootstrap process
     * so generation does not fork a subprocess for every target lookup. */
    if (strcmp(cmd.data, "uname") == 0 && args_value.as.list->len == 1 &&
        args_value.as.list->items[0].kind == TY_VALUE_STRING) {
        const char *arg = args_value.as.list->items[0].as.s->data;
        char *cache = NULL;
        if (arg && strcmp(arg, "-m") == 0) cache = cached_uname_machine;
        if (arg && strcmp(arg, "-s") == 0) cache = cached_uname_system;
        if (cache && cache[0] != '\0') {
            TyValue result = ty_dict();
            ty_dict_set(&result, "ok", ty_bool(true));
            ty_dict_set(&result, "status", ty_int(0));
            ty_dict_set(&result, "stdout", ty_string_value(ty_string_from_cstr(cache)));
            ty_dict_set(&result, "stderr", ty_string_value(ty_string_from_cstr("")));
            ty_value_free(&args_value);
            ty_string_free(&cmd);
            *out = result;
            return 0;
        }
    }

    size_t argc = args_value.as.list->len + 1u;
    char **argv = (char **)calloc(argc + 1u, sizeof(char *));
    if (!argv) {
        ty_string_free(&cmd);
        ty_value_free(&args_value);
        return -1;
    }
    argv[0] = cmd.data;
    for (size_t i = 0; i < args_value.as.list->len; i++) {
        TyString arg = value_to_string(&args_value.as.list->items[i]);
        if (!arg.data) {
            for (size_t j = 1; j < i + 1; j++) free(argv[j]);
            free(argv);
            ty_string_free(&cmd);
            ty_value_free(&args_value);
            return -1;
        }
        argv[i + 1] = arg.data;
    }
    argv[argc] = NULL;

    char stdout_template[] = "/tmp/tyrionc_run_tool_stdout_XXXXXX";
    char stderr_template[] = "/tmp/tyrionc_run_tool_stderr_XXXXXX";
    int stdout_fd = mkstemp(stdout_template);
    int stderr_fd = mkstemp(stderr_template);
    if (stdout_fd < 0 || stderr_fd < 0) {
        if (stdout_fd >= 0) close(stdout_fd);
        if (stderr_fd >= 0) close(stderr_fd);
        for (size_t i = 1; i < argc; i++) free(argv[i]);
        free(argv);
        ty_string_free(&cmd);
        ty_value_free(&args_value);
        return -1;
    }
    unlink(stdout_template);
    unlink(stderr_template);

    pid_t pid = fork();
    int status = 127;
    if (pid == 0) {
        (void)dup2(stdout_fd, STDOUT_FILENO);
        (void)dup2(stderr_fd, STDERR_FILENO);
        close(stdout_fd);
        close(stderr_fd);
        execvp(argv[0], argv);
        _exit(127);
    } else if (pid > 0) {
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    } else {
        status = 127;
    }

    char *stdout_text = read_fd_all_and_close(stdout_fd);
    char *stderr_text = read_fd_all_and_close(stderr_fd);
    if (!stdout_text) stdout_text = strdup("");
    if (!stderr_text) stderr_text = strdup("");
    if (strcmp(cmd.data, "uname") == 0 && args_value.kind == TY_VALUE_LIST &&
        args_value.as.list->len == 1 && args_value.as.list->items[0].kind == TY_VALUE_STRING &&
        stdout_text) {
        const char *arg = args_value.as.list->items[0].as.s->data;
        char *cache = NULL;
        if (arg && strcmp(arg, "-m") == 0) cache = cached_uname_machine;
        if (arg && strcmp(arg, "-s") == 0) cache = cached_uname_system;
        if (cache) {
            size_t n = strlen(stdout_text);
            if (n >= 64u) n = 63u;
            memcpy(cache, stdout_text, n);
            cache[n] = '\0';
        }
    }
    int exit_code = 127;
    if (pid > 0 && WIFEXITED(status)) exit_code = WEXITSTATUS(status);
    else if (pid > 0 && WIFSIGNALED(status)) exit_code = 128 + WTERMSIG(status);

    TyValue result = ty_dict();
    ty_dict_set(&result, "ok", ty_bool(pid > 0 && exit_code == 0));
    ty_dict_set(&result, "status", ty_int(exit_code));
    ty_dict_set(&result, "stdout", ty_string_value(ty_string_from_cstr(stdout_text ? stdout_text : "")));
    ty_dict_set(&result, "stderr", ty_string_value(ty_string_from_cstr(stderr_text ? stderr_text : "")));
    free(stdout_text);
    free(stderr_text);
    for (size_t i = 1; i < argc; i++) free(argv[i]);
    free(argv);
    ty_string_free(&cmd);
    ty_value_free(&args_value);
    *out = result;
    return 0;
}

static char *read_text_file_c(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        return NULL;
    }
    long size = ftell(f);
    if (size < 0 || fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        return NULL;
    }
    char *buf = (char *)malloc((size_t)size + 1u);
    if (!buf) {
        fclose(f);
        return NULL;
    }
    size_t got = fread(buf, 1, (size_t)size, f);
    fclose(f);
    buf[got] = '\0';
    return buf;
}

static int write_text_file_c(const char *path, const char *text) {
    FILE *f = fopen(path, "wb");
    if (!f) return -1;
    size_t len = text ? strlen(text) : 0;
    int ok = fwrite(text ? text : "", 1, len, f) == len ? 0 : -1;
    if (fclose(f) != 0) ok = -1;
    return ok;
}

static int run_argv_status(char *const argv[]) {
    pid_t pid = fork();
    if (pid == 0) {
        execvp(argv[0], argv);
        _exit(127);
    }
    if (pid < 0) return 127;
    int status = 127;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 127;
}

static int eval_native_link(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue output = ty_none();
    TyValue artifact = ty_none();
    TyValue deterministic = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &output) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &artifact) != 0 ||
        ty_eval_expr(expr->children.items[2], frame, &deterministic) != 0) {
        ty_value_free(&output);
        ty_value_free(&artifact);
        ty_value_free(&deterministic);
        return -1;
    }
    TyString output_path = value_to_string(&output);
    TyString artifact_path = value_to_string(&artifact);
    ty_value_free(&output);
    ty_value_free(&artifact);
    ty_value_free(&deterministic);
    if (!output_path.data || !artifact_path.data) {
        ty_string_free(&output_path);
        ty_string_free(&artifact_path);
        return -1;
    }
    char *artifact_text = read_text_file_c(artifact_path.data);
    if (!artifact_text) {
        ty_string_free(&output_path);
        ty_string_free(&artifact_path);
        *out = ty_bool(false);
        return 0;
    }
    const char *marker = "\n---ASM---\n";
    char *asm_start = strstr(artifact_text, marker);
    if (!asm_start) {
        free(artifact_text);
        ty_string_free(&output_path);
        ty_string_free(&artifact_path);
        *out = ty_bool(false);
        return 0;
    }
    asm_start += strlen(marker);
    size_t asm_path_len = output_path.len + 4u;
    char *asm_path = (char *)malloc(asm_path_len);
    if (!asm_path) {
        free(artifact_text);
        ty_string_free(&output_path);
        ty_string_free(&artifact_path);
        return -1;
    }
    snprintf(asm_path, asm_path_len, "%s.s", output_path.data);
    int ok = write_text_file_c(asm_path, asm_start) == 0;
    if (ok) {
        char *argv[] = {"cc", asm_path, "-o", output_path.data, "-lm", NULL};
        ok = run_argv_status(argv) == 0;
    }
    free(asm_path);
    free(artifact_text);
    ty_string_free(&output_path);
    ty_string_free(&artifact_path);
    *out = ty_bool(ok);
    return 0;
}

static int token_to_value(const TyToken *token, TyValue *out) {
    if (!token || !out) return -1;
    const char *lexeme = token->lexeme ? token->lexeme : "";
    TyValue value = ty_none();
    value.kind = TY_VALUE_TOKEN_RECORD;
    value.as.token.kind = ty_string_from_cstr(ty_token_kind_name(token->kind));
    value.as.token.text = ty_string_copy(lexeme, token->len);
    value.as.token.line = (int64_t)token->line;
    value.as.token.column = (int64_t)token->column;
    if (!value.as.token.kind.data || !value.as.token.text.data) {
        ty_value_free(&value);
        return -1;
    }
    *out = value;
    return 0;
}

static int eval_native_token_record(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    if (!expr || expr->children.len != 4 || !out) return -1;
    TyValue kind = ty_none();
    TyValue text = ty_none();
    TyValue line = ty_none();
    TyValue column = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &kind) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &text) != 0 ||
        ty_eval_expr(expr->children.items[2], frame, &line) != 0 ||
        ty_eval_expr(expr->children.items[3], frame, &column) != 0 ||
        line.kind != TY_VALUE_INT || column.kind != TY_VALUE_INT) {
        ty_value_free(&kind);
        ty_value_free(&text);
        ty_value_free(&line);
        ty_value_free(&column);
        return -1;
    }
    TyValue value = ty_none();
    value.kind = TY_VALUE_TOKEN_RECORD;
    value.as.token.kind = value_to_string(&kind);
    value.as.token.text = value_to_string(&text);
    value.as.token.line = line.as.i;
    value.as.token.column = column.as.i;
    ty_value_free(&kind);
    ty_value_free(&text);
    ty_value_free(&line);
    ty_value_free(&column);
    if (!value.as.token.kind.data || !value.as.token.text.data) {
        ty_value_free(&value);
        return -1;
    }
    *out = value;
    return 0;
}

static int eval_native_ast_record(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    if (!expr || expr->children.len != 1 || !out) return -1;
    TyValue kind = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &kind) != 0 ||
        kind.kind != TY_VALUE_STRING) {
        ty_value_free(&kind);
        return -1;
    }
    TyValue record = ty_ast_record();
    if (ty_dict_set(&record, "kind", kind) != 0 ||
        ty_dict_set(&record, "items", ty_list()) != 0) {
        ty_value_free(&record);
        return -1;
    }
    *out = record;
    return 0;
}

static int eval_native_lex(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue source_value = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &source_value) != 0) return -1;
    TyString source_text = value_to_string(&source_value);
    ty_value_free(&source_value);
    if (!source_text.data) return -1;

    TySource source;
    source.path = "<native-lex>";
    source.text = source_text.data;
    source.len = source_text.len;
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) {
        ty_string_free(&source_text);
        return -1;
    }

    TyValue list = ty_list();
    for (size_t i = 0; i < tokens.len; i++) {
        TyValue token_value = ty_none();
        if (token_to_value(&tokens.items[i], &token_value) != 0 ||
            ty_list_append(&list, token_value) != 0) {
            ty_value_free(&token_value);
            ty_value_free(&list);
            ty_token_list_free(&tokens);
            ty_string_free(&source_text);
            return -1;
        }
    }
    ty_token_list_free(&tokens);
    ty_string_free(&source_text);
    *out = list;
    return 0;
}

static int ast_set_owned(TyValue *dict, const char *key, TyValue value) {
    return ty_dict_set(dict, key, value);
}

static int ast_set_string(TyValue *dict, const char *key, const char *value) {
    return ast_set_owned(dict, key, ty_string_value(ty_string_from_cstr(value ? value : "")));
}

static int ast_set_string_span(TyValue *dict, const char *key, TyString value) {
    return ast_set_owned(dict, key, ty_string_value(ty_string_copy(value.data ? value.data : "", value.len)));
}

static int ast_base(const char *kind, TyValue *out) {
    TyValue dict = ty_ast_record();
    if (ast_set_string(&dict, "kind", kind) != 0 ||
        ast_set_owned(&dict, "items", ty_list()) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int ast_parameter_record(TyString name, bool vararg, bool has_default, TyValue default_value, TyValue *out) {
    TyValue record = ty_none();
    if (ast_base("parameter", &record) != 0 ||
        ast_set_string_span(&record, "name", name) != 0 ||
        ast_set_owned(&record, "vararg", ty_bool(vararg)) != 0 ||
        ast_set_owned(&record, "has_default", ty_bool(has_default)) != 0 ||
        ast_set_owned(&record, "default", default_value) != 0) {
        ty_value_free(&record);
        return -1;
    }
    *out = record;
    return 0;
}

static int ast_value_node(const char *kind, TyValue value, TyValue *out) {
    TyValue dict;
    if (ast_base(kind, &dict) != 0) {
        ty_value_free(&value);
        return -1;
    }
    if (ast_set_owned(&dict, "value", value) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int ast_var_node(TyString name, TyValue *out) {
    return ast_value_node("var", ty_string_value(ty_string_copy(name.data ? name.data : "", name.len)), out);
}

static int ast_binary_node(const char *op, TyValue left, TyValue right, TyValue *out) {
    TyValue dict;
    if (ast_base("binary", &dict) != 0) {
        ty_value_free(&left);
        ty_value_free(&right);
        return -1;
    }
    if (ast_set_string(&dict, "op", op) != 0 ||
        ast_set_owned(&dict, "left", left) != 0 ||
        ast_set_owned(&dict, "right", right) != 0) {
        ty_value_free(&dict);
        ty_value_free(&right);
        return -1;
    }
    *out = dict;
    return 0;
}

static int ast_call_node(const char *kind, TyValue callee_or_receiver, const char *name, TyValue args, TyValue *out) {
    TyValue dict;
    if (ast_base(kind, &dict) != 0) {
        ty_value_free(&callee_or_receiver);
        ty_value_free(&args);
        return -1;
    }
    int rc = 0;
    if (strcmp(kind, "call") == 0) {
        rc = ast_set_owned(&dict, "callee", callee_or_receiver);
    } else {
        rc = ast_set_owned(&dict, "receiver", callee_or_receiver);
        if (rc == 0) rc = ast_set_string(&dict, "name", name);
    }
    if (rc != 0 || ast_set_owned(&dict, "args", args) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int ast_attr_index_slice_node(const char *kind, TyValue receiver, const char *name, TyValue first, TyValue second, TyValue *out) {
    TyValue dict;
    if (ast_base(kind, &dict) != 0) {
        ty_value_free(&receiver);
        ty_value_free(&first);
        ty_value_free(&second);
        return -1;
    }
    int rc = ast_set_owned(&dict, "receiver", receiver);
    if (rc == 0 && strcmp(kind, "attr") == 0) rc = ast_set_string(&dict, "name", name);
    if (rc == 0 && strcmp(kind, "index") == 0) rc = ast_set_owned(&dict, "index", first);
    if (rc == 0 && strcmp(kind, "slice") == 0) rc = ast_set_owned(&dict, "start", first);
    if (rc == 0 && strcmp(kind, "slice") == 0) rc = ast_set_owned(&dict, "stop", second);
    if (rc != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static const char *expr_op_text(TyTokenKind op) {
    switch (op) {
        case TY_TOKEN_PLUS: return "+";
        case TY_TOKEN_MINUS: return "-";
        case TY_TOKEN_STAR: return "*";
        case TY_TOKEN_SLASH: return "/";
        case TY_TOKEN_FLOOR: return "//";
        case TY_TOKEN_POW: return "**";
        case TY_TOKEN_PERCENT: return "%";
        case TY_TOKEN_AMP: return "&";
        case TY_TOKEN_CARET: return "^";
        case TY_TOKEN_PIPE: return "|";
        case TY_TOKEN_LSHIFT: return "<<";
        case TY_TOKEN_RSHIFT: return ">>";
        case TY_TOKEN_TILDE: return "~";
        case TY_TOKEN_EQEQ: return "==";
        case TY_TOKEN_NE: return "!=";
        case TY_TOKEN_LT: return "<";
        case TY_TOKEN_LE: return "<=";
        case TY_TOKEN_GT: return ">";
        case TY_TOKEN_GE: return ">=";
        case TY_TOKEN_KW_IN: return "in";
        case TY_TOKEN_KW_AND: return "and";
        case TY_TOKEN_KW_OR: return "or";
        case TY_TOKEN_KW_NOT: return "not";
        default: return "";
    }
}

static int expr_to_ast_value(const TyExpr *expr, TyValue *out);

static int expr_children_to_ast_list(const TyExpr *expr, TyValue *out) {
    TyValue list = ty_list();
    for (size_t i = 0; expr && i < expr->children.len; i++) {
        TyValue item = ty_none();
        if (expr_to_ast_value(expr->children.items[i], &item) != 0 ||
            ty_list_append(&list, item) != 0) {
            ty_value_free(&item);
            ty_value_free(&list);
            return -1;
        }
    }
    *out = list;
    return 0;
}

static int expr_to_ast_value(const TyExpr *expr, TyValue *out) {
    if (!expr) return ast_value_node("none", ty_none(), out);
    switch (expr->kind) {
        case TY_EXPR_NONE:
            return ast_value_node("none", ty_none(), out);
        case TY_EXPR_BOOL:
            return ast_value_node("bool", ty_bool(expr->bool_value), out);
        case TY_EXPR_INT:
            return ast_value_node("int", ty_int(expr->int_value), out);
        case TY_EXPR_FLOAT:
            return ast_value_node("float", ty_float(expr->float_value), out);
        case TY_EXPR_STRING:
            return ast_value_node("string", ty_string_value(ty_string_copy(expr->text.data ? expr->text.data : "", expr->text.len)), out);
        case TY_EXPR_VAR:
            return ast_var_node(expr->text, out);
        case TY_EXPR_KWARG: {
            TyValue value = ty_none();
            TyValue dict;
            if (expr_to_ast_value(expr->left, &value) != 0 || ast_base("kwarg", &dict) != 0) {
                ty_value_free(&value);
                return -1;
            }
            if (ast_set_string_span(&dict, "name", expr->text) != 0 ||
                ast_set_owned(&dict, "value", value) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_STARRED: {
            TyValue value = ty_none();
            TyValue dict;
            if (expr_to_ast_value(expr->left, &value) != 0) {
                ty_value_free(&value);
                return -1;
            }
            if (ast_base("starred", &dict) != 0) {
                ty_value_free(&value);
                return -1;
            }
            if (ast_set_owned(&dict, "value", value) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_LAMBDA: {
            TyValue body = ty_none();
            TyValue params = ty_list();
            TyValue dict;
            if (ty_list_append(&params, ty_string_value(ty_string_copy(expr->text.data ? expr->text.data : "", expr->text.len))) != 0 ||
                expr_to_ast_value(expr->left, &body) != 0 ||
                ast_base("lambda", &dict) != 0) {
                ty_value_free(&params);
                ty_value_free(&body);
                return -1;
            }
            if (ast_set_owned(&dict, "params", params) != 0 ||
                ast_set_owned(&dict, "body", body) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_CALL: {
            TyValue callee = ty_none();
            TyValue args = ty_none();
            if (expr_to_ast_value(expr->left, &callee) != 0 ||
                expr_children_to_ast_list(expr, &args) != 0) {
                ty_value_free(&callee);
                ty_value_free(&args);
                return -1;
            }
            return ast_call_node("call", callee, NULL, args, out);
        }
        case TY_EXPR_METHOD_CALL: {
            TyValue receiver = ty_none();
            TyValue args = ty_none();
            if (expr_to_ast_value(expr->left, &receiver) != 0 ||
                expr_children_to_ast_list(expr, &args) != 0) {
                ty_value_free(&receiver);
                ty_value_free(&args);
                return -1;
            }
            char *name = expr->text.data ? expr->text.data : "";
            return ast_call_node("method_call", receiver, name, args, out);
        }
        case TY_EXPR_ATTR: {
            TyValue receiver = ty_none();
            if (expr_to_ast_value(expr->left, &receiver) != 0) return -1;
            return ast_attr_index_slice_node("attr", receiver, expr->text.data ? expr->text.data : "", ty_none(), ty_none(), out);
        }
        case TY_EXPR_INDEX: {
            TyValue receiver = ty_none();
            TyValue index = ty_none();
            if (expr_to_ast_value(expr->left, &receiver) != 0 ||
                expr_to_ast_value(expr->right, &index) != 0) {
                ty_value_free(&receiver);
                ty_value_free(&index);
                return -1;
            }
            return ast_attr_index_slice_node("index", receiver, NULL, index, ty_none(), out);
        }
        case TY_EXPR_SLICE: {
            TyValue receiver = ty_none();
            TyValue start = ty_none();
            TyValue stop = ty_none();
            if (expr_to_ast_value(expr->left, &receiver) != 0) return -1;
            if (expr->right) {
                if (expr_to_ast_value(expr->right, &start) != 0) {
                    ty_value_free(&receiver);
                    return -1;
                }
            } else if (ast_value_node("none", ty_none(), &start) != 0) {
                ty_value_free(&receiver);
                return -1;
            }
            if (expr->children.len > 0) {
                if (expr_to_ast_value(expr->children.items[0], &stop) != 0) {
                    ty_value_free(&receiver);
                    ty_value_free(&start);
                    return -1;
                }
            } else if (ast_value_node("none", ty_none(), &stop) != 0) {
                ty_value_free(&receiver);
                ty_value_free(&start);
                return -1;
            }
            return ast_attr_index_slice_node("slice", receiver, NULL, start, stop, out);
        }
        case TY_EXPR_BINARY: {
            TyValue left = ty_none();
            TyValue right = ty_none();
            if (expr_to_ast_value(expr->left, &left) != 0 ||
                expr_to_ast_value(expr->right, &right) != 0) {
                ty_value_free(&left);
                ty_value_free(&right);
                return -1;
            }
            return ast_binary_node(expr_op_text(expr->op), left, right, out);
        }
        case TY_EXPR_UNARY: {
            TyValue inner = ty_none();
            if (expr_to_ast_value(expr->left, &inner) != 0) return -1;
            if (expr->op == TY_TOKEN_MINUS) {
                TyValue zero = ty_none();
                if (ast_value_node("int", ty_int(0), &zero) != 0) {
                    ty_value_free(&inner);
                    return -1;
                }
                return ast_binary_node("-", zero, inner, out);
            }
            TyValue dict;
            if (ast_base("unary", &dict) != 0) {
                ty_value_free(&inner);
                return -1;
            }
            if (ast_set_string(&dict, "op", expr_op_text(expr->op)) != 0 ||
                ast_set_owned(&dict, "value", inner) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_LIST:
        case TY_EXPR_TUPLE:
        case TY_EXPR_SET: {
            TyValue items = ty_none();
            TyValue dict;
            const char *kind = "list";
            if (expr->kind == TY_EXPR_TUPLE) kind = "tuple";
            if (expr->kind == TY_EXPR_SET) kind = "set";
            if (expr_children_to_ast_list(expr, &items) != 0 || ast_base(kind, &dict) != 0) {
                ty_value_free(&items);
                return -1;
            }
            if (ast_set_owned(&dict, "items", items) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_DICT: {
            TyValue entries = ty_list();
            TyValue dict;
            for (size_t i = 0; i + 1 < expr->children.len; i += 2) {
                TyValue key = ty_none();
                TyValue value = ty_none();
                TyValue entry = ty_none();
                if (expr_to_ast_value(expr->children.items[i], &key) != 0 ||
                    expr_to_ast_value(expr->children.items[i + 1], &value) != 0 ||
                    ast_base("dict_entry", &entry) != 0 ||
                    ast_set_owned(&entry, "key", key) != 0 ||
                    ast_set_owned(&entry, "value", value) != 0 ||
                    ty_list_append(&entries, entry) != 0) {
                    ty_value_free(&key);
                    ty_value_free(&value);
                    ty_value_free(&entry);
                    ty_value_free(&entries);
                    return -1;
                }
            }
            if (ast_base("dict", &dict) != 0) {
                ty_value_free(&entries);
                return -1;
            }
            if (ast_set_owned(&dict, "entries", entries) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_LIST_COMP:
        case TY_EXPR_DICT_COMP: {
            TyValue dict;
            TyValue expr_value = ty_none();
            TyValue key = ty_none();
            TyValue value = ty_none();
            TyValue iterable = ty_none();
            TyValue condition = ty_none();
            if (ast_base("comprehension", &dict) != 0) return -1;
            if (expr->kind == TY_EXPR_LIST_COMP) {
                if (expr_to_ast_value(expr->left, &expr_value) != 0 ||
                    ast_value_node("none", ty_none(), &key) != 0 ||
                    ast_value_node("none", ty_none(), &value) != 0 ||
                    expr_to_ast_value(expr->right, &iterable) != 0) {
                    ty_value_free(&dict);
                    return -1;
                }
                if (ast_set_string(&dict, "out_kind", "list") != 0) {
                    ty_value_free(&dict);
                    return -1;
                }
            } else {
                if (ast_value_node("none", ty_none(), &expr_value) != 0 ||
                    expr_to_ast_value(expr->left, &key) != 0 ||
                    expr_to_ast_value(expr->right, &value) != 0 ||
                    (expr->children.len > 0 ? expr_to_ast_value(expr->children.items[0], &iterable) : ast_value_node("none", ty_none(), &iterable)) != 0) {
                    ty_value_free(&dict);
                    return -1;
                }
                if (ast_set_string(&dict, "out_kind", "dict") != 0) {
                    ty_value_free(&dict);
                    return -1;
                }
            }
            if (expr->children.len > (expr->kind == TY_EXPR_DICT_COMP ? 1u : 0u)) {
                size_t cond_idx = expr->kind == TY_EXPR_DICT_COMP ? 1u : 0u;
                if (expr_to_ast_value(expr->children.items[cond_idx], &condition) != 0) {
                    ty_value_free(&dict);
                    return -1;
                }
            } else if (ast_value_node("bool", ty_bool(true), &condition) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            if (ast_set_owned(&dict, "expr", expr_value) != 0 ||
                ast_set_owned(&dict, "key", key) != 0 ||
                ast_set_owned(&dict, "value", value) != 0 ||
                ast_set_string_span(&dict, "target", expr->text) != 0 ||
                ast_set_owned(&dict, "iterable", iterable) != 0 ||
                ast_set_owned(&dict, "condition", condition) != 0) {
                ty_value_free(&dict);
                return -1;
            }
            *out = dict;
            return 0;
        }
        default:
            return -1;
    }
}

static TyTokenKind token_kind_from_name(const char *name) {
#define TK(text, kind) if (strcmp(name, text) == 0) return kind
    TK("EOF", TY_TOKEN_EOF); TK("NEWLINE", TY_TOKEN_NEWLINE); TK("INDENT", TY_TOKEN_INDENT); TK("DEDENT", TY_TOKEN_DEDENT);
    TK("IDENTIFIER", TY_TOKEN_IDENTIFIER); TK("INT", TY_TOKEN_INT); TK("FLOAT", TY_TOKEN_FLOAT); TK("STRING", TY_TOKEN_STRING);
    TK("LPAREN", TY_TOKEN_LPAREN); TK("RPAREN", TY_TOKEN_RPAREN); TK("LBRACE", TY_TOKEN_LBRACE); TK("RBRACE", TY_TOKEN_RBRACE);
    TK("LBRACKET", TY_TOKEN_LBRACKET); TK("RBRACKET", TY_TOKEN_RBRACKET); TK("COMMA", TY_TOKEN_COMMA); TK("COLON", TY_TOKEN_COLON);
    TK("DOT", TY_TOKEN_DOT); TK("PLUS", TY_TOKEN_PLUS); TK("MINUS", TY_TOKEN_MINUS); TK("STAR", TY_TOKEN_STAR); TK("SLASH", TY_TOKEN_SLASH);
    TK("PERCENT", TY_TOKEN_PERCENT); TK("PLUSEQ", TY_TOKEN_PLUSEQ); TK("PIPE", TY_TOKEN_PIPE); TK("PIPEEQ", TY_TOKEN_PIPEEQ); TK("FLOOR", TY_TOKEN_FLOOR); TK("FLOOREQ", TY_TOKEN_FLOOREQ); TK("POW", TY_TOKEN_POW); TK("POWEQ", TY_TOKEN_POWEQ); TK("AMP", TY_TOKEN_AMP); TK("CARET", TY_TOKEN_CARET); TK("TILDE", TY_TOKEN_TILDE); TK("LSHIFT", TY_TOKEN_LSHIFT); TK("RSHIFT", TY_TOKEN_RSHIFT); TK("AMPEQ", TY_TOKEN_AMPEQ); TK("CARETEQ", TY_TOKEN_CARETEQ); TK("LSHIFTEQ", TY_TOKEN_LSHIFTEQ); TK("RSHIFTEQ", TY_TOKEN_RSHIFTEQ); TK("EQ", TY_TOKEN_EQ); TK("EQEQ", TY_TOKEN_EQEQ); TK("NE", TY_TOKEN_NE);
    TK("LT", TY_TOKEN_LT); TK("LE", TY_TOKEN_LE); TK("GT", TY_TOKEN_GT); TK("GE", TY_TOKEN_GE);
    TK("KW_DEF", TY_TOKEN_KW_DEF); TK("KW_DEL", TY_TOKEN_KW_DEL); TK("KW_CLASS", TY_TOKEN_KW_CLASS); TK("KW_IF", TY_TOKEN_KW_IF); TK("KW_ELIF", TY_TOKEN_KW_ELIF);
    TK("KW_ELSE", TY_TOKEN_KW_ELSE); TK("KW_WHILE", TY_TOKEN_KW_WHILE); TK("KW_FOR", TY_TOKEN_KW_FOR); TK("KW_IN", TY_TOKEN_KW_IN);
    TK("KW_RETURN", TY_TOKEN_KW_RETURN); TK("KW_RAISE", TY_TOKEN_KW_RAISE); TK("KW_TRY", TY_TOKEN_KW_TRY); TK("KW_EXCEPT", TY_TOKEN_KW_EXCEPT);
    TK("KW_FINALLY", TY_TOKEN_KW_FINALLY); TK("KW_WITH", TY_TOKEN_KW_WITH); TK("KW_AS", TY_TOKEN_KW_AS); TK("KW_AND", TY_TOKEN_KW_AND);
    TK("KW_OR", TY_TOKEN_KW_OR); TK("KW_NOT", TY_TOKEN_KW_NOT); TK("KW_TRUE", TY_TOKEN_KW_TRUE); TK("KW_FALSE", TY_TOKEN_KW_FALSE);
    TK("KW_NONE", TY_TOKEN_KW_NONE); TK("KW_BREAK", TY_TOKEN_KW_BREAK); TK("KW_CONTINUE", TY_TOKEN_KW_CONTINUE);
    TK("KW_UNLESS", TY_TOKEN_KW_UNLESS); TK("KW_LAMBDA", TY_TOKEN_KW_LAMBDA); TK("KW_YIELD", TY_TOKEN_KW_YIELD);
#undef TK
    return TY_TOKEN_UNKNOWN;
}

static int token_list_from_value(const TyValue *value, TyTokenList *out, char ***owned_lexemes, size_t *owned_count) {
    if (!value || value->kind != TY_VALUE_LIST || !out || !owned_lexemes || !owned_count) return -1;
    memset(out, 0, sizeof(*out));
    *owned_lexemes = (char **)calloc(value->as.list->len ? value->as.list->len : 1u, sizeof(char *));
    *owned_count = 0;
    if (!*owned_lexemes) return -1;
    out->items = (TyToken *)calloc(value->as.list->len ? value->as.list->len : 1u, sizeof(TyToken));
    if (!out->items) {
        free(*owned_lexemes);
        *owned_lexemes = NULL;
        return -1;
    }
    out->cap = value->as.list->len;
    for (size_t i = 0; i < value->as.list->len; i++) {
        const TyValue *token_value = &value->as.list->items[i];
        if (token_value->kind != TY_VALUE_TOKEN_RECORD) return -1;
        char *lexeme = (char *)malloc(token_value->as.token.text.len + 1u);
        if (!lexeme) return -1;
        memcpy(lexeme, token_value->as.token.text.data ? token_value->as.token.text.data : "", token_value->as.token.text.len);
        lexeme[token_value->as.token.text.len] = '\0';
        (*owned_lexemes)[(*owned_count)++] = lexeme;
        TyToken token;
        token.kind = token_kind_from_name(token_value->as.token.kind.data ? token_value->as.token.kind.data : "");
        token.lexeme = lexeme;
        token.len = token_value->as.token.text.len;
        token.line = (size_t)token_value->as.token.line;
        token.column = (size_t)token_value->as.token.column;
        out->items[out->len++] = token;
    }
    return 0;
}

static void reconstructed_token_list_free(TyTokenList *tokens, char **owned_lexemes, size_t owned_count) {
    if (owned_lexemes) {
        for (size_t i = 0; i < owned_count; i++) free(owned_lexemes[i]);
        free(owned_lexemes);
    }
    free(tokens ? tokens->items : NULL);
    if (tokens) memset(tokens, 0, sizeof(*tokens));
}

typedef struct NativeAstParser {
    const TyTokenList *tokens;
    size_t pos;
    size_t end;
    size_t failure_pos;
} NativeAstParser;

static void native_record_failure(NativeAstParser *parser, size_t pos) {
    if (!parser || parser->end == 0) return;
    if (pos >= parser->end) pos = parser->end - 1u;
    if (parser->failure_pos == (size_t)-1 || pos > parser->failure_pos) parser->failure_pos = pos;
}

static void native_skip_newlines(NativeAstParser *parser) {
    while (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_NEWLINE) parser->pos++;
}

static bool native_match(NativeAstParser *parser, TyTokenKind kind) {
    if (parser->pos >= parser->end || parser->tokens->items[parser->pos].kind != kind) return false;
    parser->pos++;
    return true;
}

static int native_expect(NativeAstParser *parser, TyTokenKind kind) {
    if (native_match(parser, kind)) return 0;
    native_record_failure(parser, parser->pos);
    return -1;
}

static size_t native_find_top_kind(const TyTokenList *tokens, size_t start, size_t end, TyTokenKind wanted) {
    int depth = 0;
    for (size_t i = start; i < end && i < tokens->len; i++) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth > 0) depth--;
        } else if (depth == 0 && kind == wanted) {
            return i;
        }
    }
    return end;
}

static size_t native_find_param_end(const TyTokenList *tokens, size_t start, size_t end) {
    int depth = 0;
    for (size_t i = start; i < end && i < tokens->len; i++) {
        TyTokenKind kind = tokens->items[i].kind;
        if (kind == TY_TOKEN_LPAREN || kind == TY_TOKEN_LBRACKET || kind == TY_TOKEN_LBRACE) depth++;
        else if (kind == TY_TOKEN_RPAREN || kind == TY_TOKEN_RBRACKET || kind == TY_TOKEN_RBRACE) {
            if (depth == 0 && kind == TY_TOKEN_RPAREN) return i;
            if (depth > 0) depth--;
        } else if (depth == 0 && kind == TY_TOKEN_COMMA) {
            return i;
        }
    }
    return end;
}

static int native_parse_expr_span(const TyTokenList *tokens, size_t start, size_t end, TyValue *out) {
    while (start < end && (tokens->items[start].kind == TY_TOKEN_NEWLINE || tokens->items[start].kind == TY_TOKEN_INDENT || tokens->items[start].kind == TY_TOKEN_DEDENT)) start++;
    while (end > start && (tokens->items[end - 1].kind == TY_TOKEN_NEWLINE || tokens->items[end - 1].kind == TY_TOKEN_INDENT || tokens->items[end - 1].kind == TY_TOKEN_DEDENT)) end--;
    TyExpr *expr = NULL;
    if (start >= end || ty_parse_expression_tokens(tokens, start, end, &expr) != 0) return -1;
    int rc = expr_to_ast_value(expr, out);
    ty_expr_free(expr);
    return rc;
}

static int native_parse_expr(NativeAstParser *parser, size_t start, size_t end, TyValue *out) {
    if (native_parse_expr_span(parser->tokens, start, end, out) == 0) return 0;
    size_t failure = end;
    if (parser->end > 0 && failure >= parser->end) failure = parser->end - 1u;
    if (failure > 0 && parser->tokens->items[failure].kind == TY_TOKEN_EOF &&
        parser->tokens->items[failure - 1u].kind == TY_TOKEN_NEWLINE) {
        failure--;
    }
    native_record_failure(parser, failure);
    return -1;
}

static int native_parse_statement(NativeAstParser *parser, TyValue *out);

static int native_parse_statement_list(NativeAstParser *parser, TyTokenKind stop_kind, TyValue *out) {
    TyValue list = ty_list();
    native_skip_newlines(parser);
    while (parser->pos < parser->end && parser->tokens->items[parser->pos].kind != stop_kind && parser->tokens->items[parser->pos].kind != TY_TOKEN_EOF) {
        TyValue stmt = ty_none();
        size_t before = parser->pos;
        if (native_parse_statement(parser, &stmt) != 0 || parser->pos <= before ||
            ty_list_append(&list, stmt) != 0) {
            native_record_failure(parser, parser->pos > before ? parser->pos : before);
            ty_value_free(&stmt);
            ty_value_free(&list);
            return -1;
        }
        native_skip_newlines(parser);
    }
    *out = list;
    return 0;
}

static int native_parse_block(NativeAstParser *parser, TyValue *out) {
    if (native_match(parser, TY_TOKEN_LBRACE)) {
        if (native_parse_statement_list(parser, TY_TOKEN_RBRACE, out) != 0) return -1;
        return native_expect(parser, TY_TOKEN_RBRACE);
    }
    if (native_expect(parser, TY_TOKEN_NEWLINE) != 0) return -1;
    native_skip_newlines(parser);
    if (native_expect(parser, TY_TOKEN_INDENT) != 0) return -1;
    if (native_parse_statement_list(parser, TY_TOKEN_DEDENT, out) != 0) return -1;
    return native_expect(parser, TY_TOKEN_DEDENT);
}

static int native_ast_function(const char *name, TyValue params, TyValue body, TyValue *out) {
    TyValue dict;
    if (ast_base("function", &dict) != 0) {
        ty_value_free(&params);
        ty_value_free(&body);
        return -1;
    }
    if (ast_set_string(&dict, "name", name) != 0 ||
        ast_set_owned(&dict, "params", params) != 0 ||
        ast_set_owned(&dict, "body", body) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int native_parse_function(NativeAstParser *parser, TyValue *out) {
    if (native_expect(parser, TY_TOKEN_KW_DEF) != 0) return -1;
    if (parser->pos >= parser->end || parser->tokens->items[parser->pos].kind != TY_TOKEN_IDENTIFIER) return -1;
    TyString name = ty_string_copy(parser->tokens->items[parser->pos].lexeme, parser->tokens->items[parser->pos].len);
    parser->pos++;
    if (native_expect(parser, TY_TOKEN_LPAREN) != 0) {
        ty_string_free(&name);
        return -1;
    }
    TyValue params = ty_list();
    while (parser->pos < parser->end && parser->tokens->items[parser->pos].kind != TY_TOKEN_RPAREN) {
        bool vararg = false;
        if (parser->tokens->items[parser->pos].kind == TY_TOKEN_STAR) {
            vararg = true;
            parser->pos++;
        }
        if (parser->tokens->items[parser->pos].kind != TY_TOKEN_IDENTIFIER) {
            ty_value_free(&params);
            ty_string_free(&name);
            return -1;
        }
        TyString param_name = ty_string_copy(parser->tokens->items[parser->pos].lexeme, parser->tokens->items[parser->pos].len);
        parser->pos++;
        if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_EQ) {
            parser->pos++;
            size_t def_end = native_find_param_end(parser->tokens, parser->pos, parser->end);
            TyValue def = ty_none();
            TyValue param = ty_none();
            if (native_parse_expr(parser, parser->pos, def_end, &def) != 0 ||
                ast_parameter_record(param_name, vararg, true, def, &param) != 0 ||
                ty_list_append(&params, param) != 0) {
                ty_string_free(&param_name);
                ty_value_free(&param);
                ty_value_free(&params);
                ty_string_free(&name);
                return -1;
            }
            parser->pos = def_end;
        } else {
            TyValue param = ty_none();
            if (ast_parameter_record(param_name, vararg, false, ty_none(), &param) != 0 ||
                ty_list_append(&params, param) != 0) {
                ty_value_free(&param);
                ty_string_free(&param_name);
                ty_value_free(&params);
                ty_string_free(&name);
                return -1;
            }
        }
        ty_string_free(&param_name);
        if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_COMMA) parser->pos++;
        else break;
    }
    if (native_expect(parser, TY_TOKEN_RPAREN) != 0 || native_expect(parser, TY_TOKEN_COLON) != 0) {
        ty_value_free(&params);
        ty_string_free(&name);
        return -1;
    }
    TyValue body = ty_none();
    if (native_parse_block(parser, &body) != 0) {
        ty_value_free(&params);
        ty_string_free(&name);
        return -1;
    }
    int rc = native_ast_function(name.data ? name.data : "", params, body, out);
    ty_string_free(&name);
    return rc;
}

static int native_parse_if(NativeAstParser *parser, TyValue *out) {
    if (native_expect(parser, TY_TOKEN_KW_IF) != 0) return -1;
    size_t colon = ty_tokens_header_colon(parser->tokens, parser->pos, parser->end);
    if (colon >= parser->end || parser->tokens->items[colon].kind != TY_TOKEN_COLON) {
        native_record_failure(parser, ty_tokens_line_end(parser->tokens, parser->pos, parser->end));
        return -1;
    }
    TyValue cond = ty_none();
    if (native_parse_expr(parser, parser->pos, colon, &cond) != 0) return -1;
    parser->pos = colon + 1;
    TyValue body = ty_none();
    if (native_parse_block(parser, &body) != 0) {
        ty_value_free(&cond);
        return -1;
    }
    native_skip_newlines(parser);
    TyValue elifs = ty_list();
    TyValue else_body = ty_list();
    while (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_KW_ELIF) {
        parser->pos++;
        size_t elif_colon = ty_tokens_header_colon(parser->tokens, parser->pos, parser->end);
        TyValue elif_cond = ty_none();
        TyValue elif_body = ty_none();
        TyValue entry = ty_none();
        if (elif_colon >= parser->end || native_parse_expr(parser, parser->pos, elif_colon, &elif_cond) != 0) {
            if (elif_colon >= parser->end) native_record_failure(parser, ty_tokens_line_end(parser->tokens, parser->pos, parser->end));
            ty_value_free(&cond); ty_value_free(&body); ty_value_free(&elifs); ty_value_free(&else_body); ty_value_free(&entry);
            return -1;
        }
        parser->pos = elif_colon + 1;
        if (native_parse_block(parser, &elif_body) != 0 ||
            ast_base("branch", &entry) != 0 ||
            ast_set_owned(&entry, "condition", elif_cond) != 0 ||
            ast_set_owned(&entry, "body", elif_body) != 0 ||
            ty_list_append(&elifs, entry) != 0) {
            ty_value_free(&elif_cond); ty_value_free(&elif_body); ty_value_free(&entry);
            ty_value_free(&cond); ty_value_free(&body); ty_value_free(&elifs); ty_value_free(&else_body);
            return -1;
        }
        native_skip_newlines(parser);
    }
    if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_KW_ELSE) {
        parser->pos++;
        if (native_expect(parser, TY_TOKEN_COLON) != 0) {
            ty_value_free(&cond); ty_value_free(&body); ty_value_free(&elifs); ty_value_free(&else_body);
            return -1;
        }
        ty_value_free(&else_body);
        if (native_parse_block(parser, &else_body) != 0) {
            ty_value_free(&cond); ty_value_free(&body); ty_value_free(&elifs);
            return -1;
        }
        native_skip_newlines(parser);
    }
    TyValue dict;
    if (ast_base("if", &dict) != 0) {
        ty_value_free(&cond); ty_value_free(&body); ty_value_free(&elifs); ty_value_free(&else_body);
        return -1;
    }
    if (ast_set_owned(&dict, "condition", cond) != 0 ||
        ast_set_owned(&dict, "body", body) != 0 ||
        ast_set_owned(&dict, "elifs", elifs) != 0 ||
        ast_set_owned(&dict, "else_body", else_body) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int native_parse_while(NativeAstParser *parser, TyValue *out) {
    if (native_expect(parser, TY_TOKEN_KW_WHILE) != 0) return -1;
    size_t colon = ty_tokens_header_colon(parser->tokens, parser->pos, parser->end);
    TyValue cond = ty_none();
    TyValue body = ty_none();
    TyValue dict;
    if (colon >= parser->end) {
        native_record_failure(parser, ty_tokens_line_end(parser->tokens, parser->pos, parser->end));
        return -1;
    }
    if (native_parse_expr(parser, parser->pos, colon, &cond) != 0) return -1;
    parser->pos = colon + 1;
    if (native_parse_block(parser, &body) != 0 || ast_base("while", &dict) != 0) {
        ty_value_free(&cond);
        ty_value_free(&body);
        return -1;
    }
    if (ast_set_owned(&dict, "condition", cond) != 0 || ast_set_owned(&dict, "body", body) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int native_parse_for(NativeAstParser *parser, TyValue *out) {
    if (native_expect(parser, TY_TOKEN_KW_FOR) != 0) return -1;
    size_t in_pos = native_find_top_kind(parser->tokens, parser->pos, parser->end, TY_TOKEN_KW_IN);
    size_t colon = ty_tokens_header_colon(parser->tokens, parser->pos, parser->end);
    if (in_pos >= colon || colon >= parser->end) return -1;
    TyValue targets = ty_list();
    for (size_t i = parser->pos; i < in_pos; i++) {
        if (parser->tokens->items[i].kind == TY_TOKEN_COMMA) continue;
        if (parser->tokens->items[i].kind != TY_TOKEN_IDENTIFIER) {
            ty_value_free(&targets);
            return -1;
        }
        if (ty_list_append(&targets, ty_string_value(ty_string_copy(parser->tokens->items[i].lexeme, parser->tokens->items[i].len))) != 0) {
            ty_value_free(&targets);
            return -1;
        }
    }
    TyValue iterable = ty_none();
    TyValue body = ty_none();
    TyValue dict;
    if (native_parse_expr(parser, in_pos + 1, colon, &iterable) != 0) {
        ty_value_free(&targets);
        return -1;
    }
    parser->pos = colon + 1;
    if (native_parse_block(parser, &body) != 0 || ast_base("for", &dict) != 0) {
        ty_value_free(&targets); ty_value_free(&iterable); ty_value_free(&body);
        return -1;
    }
    if (ast_set_owned(&dict, "targets", targets) != 0 ||
        ast_set_owned(&dict, "iterable", iterable) != 0 ||
        ast_set_owned(&dict, "body", body) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int native_parse_with(NativeAstParser *parser, TyValue *out) {
    if (native_expect(parser, TY_TOKEN_KW_WITH) != 0) return -1;
    size_t as_pos = native_find_top_kind(parser->tokens, parser->pos, parser->end, TY_TOKEN_KW_AS);
    size_t colon = ty_tokens_header_colon(parser->tokens, parser->pos, parser->end);
    if (as_pos >= colon || as_pos + 1 >= colon || parser->tokens->items[as_pos + 1].kind != TY_TOKEN_IDENTIFIER) return -1;
    TyValue resource = ty_none();
    TyValue body = ty_none();
    TyValue dict;
    if (native_parse_expr(parser, parser->pos, as_pos, &resource) != 0) return -1;
    TyString name = ty_string_copy(parser->tokens->items[as_pos + 1].lexeme, parser->tokens->items[as_pos + 1].len);
    parser->pos = colon + 1;
    if (native_parse_block(parser, &body) != 0 || ast_base("with", &dict) != 0) {
        ty_value_free(&resource); ty_value_free(&body); ty_string_free(&name);
        return -1;
    }
    if (ast_set_owned(&dict, "resource", resource) != 0 ||
        ast_set_string_span(&dict, "name", name) != 0 ||
        ast_set_owned(&dict, "body", body) != 0) {
        ty_value_free(&dict);
        ty_string_free(&name);
        return -1;
    }
    ty_string_free(&name);
    *out = dict;
    return 0;
}

static int native_parse_try(NativeAstParser *parser, TyValue *out) {
    if (native_expect(parser, TY_TOKEN_KW_TRY) != 0 || native_expect(parser, TY_TOKEN_COLON) != 0) return -1;
    TyValue body = ty_none();
    if (native_parse_block(parser, &body) != 0) return -1;
    native_skip_newlines(parser);
    TyString except_name = ty_string_from_cstr("");
    TyString except_binding = ty_string_from_cstr("");
    TyValue except_body = ty_list();
    TyValue finally_body = ty_list();
    if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_KW_EXCEPT) {
        parser->pos++;
        if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_IDENTIFIER) {
            ty_string_free(&except_name);
            except_name = ty_string_copy(parser->tokens->items[parser->pos].lexeme, parser->tokens->items[parser->pos].len);
            parser->pos++;
        }
        if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_KW_AS) {
            parser->pos++;
            if (parser->pos >= parser->end || parser->tokens->items[parser->pos].kind != TY_TOKEN_IDENTIFIER) goto fail_try;
            ty_string_free(&except_binding);
            except_binding = ty_string_copy(parser->tokens->items[parser->pos].lexeme, parser->tokens->items[parser->pos].len);
            parser->pos++;
        }
        if (native_expect(parser, TY_TOKEN_COLON) != 0) goto fail_try;
        ty_value_free(&except_body);
        if (native_parse_block(parser, &except_body) != 0) goto fail_try;
        native_skip_newlines(parser);
    }
    if (parser->pos < parser->end && parser->tokens->items[parser->pos].kind == TY_TOKEN_KW_FINALLY) {
        parser->pos++;
        if (native_expect(parser, TY_TOKEN_COLON) != 0) goto fail_try;
        ty_value_free(&finally_body);
        if (native_parse_block(parser, &finally_body) != 0) goto fail_try;
        native_skip_newlines(parser);
    }
    TyValue dict;
    if (ast_base("try", &dict) != 0) goto fail_try;
    if (ast_set_owned(&dict, "body", body) != 0 ||
        ast_set_string_span(&dict, "except_name", except_name) != 0 ||
        ast_set_string_span(&dict, "except_binding", except_binding) != 0 ||
        ast_set_owned(&dict, "except_body", except_body) != 0 ||
        ast_set_owned(&dict, "finally_body", finally_body) != 0) {
        ty_value_free(&dict);
        ty_string_free(&except_name); ty_string_free(&except_binding);
        return -1;
    }
    ty_string_free(&except_name);
    ty_string_free(&except_binding);
    *out = dict;
    return 0;
fail_try:
    ty_value_free(&body); ty_value_free(&except_body); ty_value_free(&finally_body);
    ty_string_free(&except_name); ty_string_free(&except_binding);
    return -1;
}

static int native_parse_line_meta(NativeAstParser *parser, const char *kind, TyValue *out) {
    TyString name = ty_string_from_cstr("");
    if (parser->pos + 1 < parser->end) {
        ty_string_free(&name);
        name = ty_string_copy(parser->tokens->items[parser->pos + 1].lexeme ? parser->tokens->items[parser->pos + 1].lexeme : "", parser->tokens->items[parser->pos + 1].len);
    }
    size_t line_end = ty_tokens_line_end(parser->tokens, parser->pos, parser->end);
    parser->pos = line_end;
    TyValue dict;
    if (ast_base(kind, &dict) != 0 || ast_set_string_span(&dict, "name", name) != 0) {
        ty_string_free(&name);
        ty_value_free(&dict);
        return -1;
    }
    ty_string_free(&name);
    *out = dict;
    return 0;
}

static bool token_text_equals(const TyToken *token, const char *text) {
    size_t len = strlen(text);
    return token && token->lexeme && token->len == len && memcmp(token->lexeme, text, len) == 0;
}

static int native_assign_target_node(TyValue target, TyValue value, TyValue *out) {
    TyValue dict;
    if (ast_base("assign", &dict) != 0) {
        ty_value_free(&target); ty_value_free(&value);
        return -1;
    }
    const TyValue *kind = ty_dict_get_const(&target, "kind");
    const TyValue *target_value = ty_dict_get_const(&target, "value");
    const char *name = "";
    if (kind && kind->kind == TY_VALUE_STRING && target_value && target_value->kind == TY_VALUE_STRING &&
        strcmp(kind->as.s->data, "var") == 0) {
        name = target_value->as.s->data;
    }
    if (ast_set_string(&dict, "name", name) != 0 ||
        ast_set_owned(&dict, "target", target) != 0 ||
        ast_set_owned(&dict, "value", value) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    *out = dict;
    return 0;
}

static int native_finish_statement_guard(NativeAstParser *parser, TyValue statement,
                                         size_t guard_pos, size_t line_end, TyValue *out) {
    parser->pos = line_end;
    if (guard_pos >= line_end) {
        *out = statement;
        return 0;
    }
    TyTokenKind guard_kind = parser->tokens->items[guard_pos].kind;
    if (guard_pos + 1 >= line_end) {
        native_record_failure(parser, guard_pos + 1);
        ty_value_free(&statement);
        return -1;
    }
    size_t nested_if = native_find_top_kind(parser->tokens, guard_pos + 1, line_end, TY_TOKEN_KW_IF);
    size_t nested_unless = native_find_top_kind(parser->tokens, guard_pos + 1, line_end, TY_TOKEN_KW_UNLESS);
    size_t nested_guard = nested_if < nested_unless ? nested_if : nested_unless;
    if (nested_guard < line_end) {
        parser->pos = nested_guard;
        parser->failure_pos = nested_guard;
        ty_value_free(&statement);
        return -1;
    }
    TyValue condition = ty_none();
    if (native_parse_expr(parser, guard_pos + 1, line_end, &condition) != 0) {
        ty_value_free(&statement);
        return -1;
    }
    if (guard_kind == TY_TOKEN_KW_UNLESS) {
        TyValue negated = ty_none();
        if (ast_base("unary", &negated) != 0 ||
            ast_set_string(&negated, "op", "not") != 0 ||
            ast_set_owned(&negated, "value", condition) != 0) {
            ty_value_free(&condition);
            ty_value_free(&negated);
            ty_value_free(&statement);
            return -1;
        }
        condition = negated;
    }
    TyValue body = ty_list();
    TyValue elifs = ty_list();
    TyValue else_body = ty_list();
    TyValue guarded = ty_none();
    if (ty_list_append(&body, statement) != 0 ||
        ast_base("if", &guarded) != 0 ||
        ast_set_owned(&guarded, "condition", condition) != 0 ||
        ast_set_owned(&guarded, "body", body) != 0 ||
        ast_set_owned(&guarded, "elifs", elifs) != 0 ||
        ast_set_owned(&guarded, "else_body", else_body) != 0) {
        ty_value_free(&statement);
        ty_value_free(&condition);
        ty_value_free(&body);
        ty_value_free(&elifs);
        ty_value_free(&else_body);
        ty_value_free(&guarded);
        return -1;
    }
    *out = guarded;
    return 0;
}

static int native_parse_statement(NativeAstParser *parser, TyValue *out) {
    native_skip_newlines(parser);
    if (parser->pos >= parser->end) return -1;
    TyTokenKind kind = parser->tokens->items[parser->pos].kind;
    if (kind == TY_TOKEN_KW_DEF) return native_parse_function(parser, out);
    if (kind == TY_TOKEN_KW_CLASS) {
        parser->pos++;
        if (parser->pos >= parser->end || parser->tokens->items[parser->pos].kind != TY_TOKEN_IDENTIFIER) return -1;
        TyString name = ty_string_copy(parser->tokens->items[parser->pos].lexeme, parser->tokens->items[parser->pos].len);
        parser->pos++;
        if (native_expect(parser, TY_TOKEN_COLON) != 0) {
            ty_string_free(&name);
            return -1;
        }
        TyValue body = ty_none();
        TyValue dict;
        if (native_parse_block(parser, &body) != 0 || ast_base("class", &dict) != 0) {
            ty_value_free(&body); ty_string_free(&name);
            return -1;
        }
        if (ast_set_string_span(&dict, "name", name) != 0 || ast_set_owned(&dict, "body", body) != 0) {
            ty_value_free(&dict); ty_string_free(&name);
            return -1;
        }
        ty_string_free(&name);
        *out = dict;
        return 0;
    }
    /*
     * module/export are contextual declaration words, not reserved
     * identifiers. The compiler backend deliberately uses `module` as a
     * parameter and local name, so classify metadata only for the declaration
     * shape `module <identifier>` / `export <identifier>`.
     */
    if (kind == TY_TOKEN_IDENTIFIER && parser->pos + 1 < parser->end &&
        parser->tokens->items[parser->pos + 1].kind == TY_TOKEN_IDENTIFIER &&
        token_text_equals(&parser->tokens->items[parser->pos], "module")) {
        return native_parse_line_meta(parser, "module", out);
    }
    if (kind == TY_TOKEN_IDENTIFIER && parser->pos + 1 < parser->end &&
        parser->tokens->items[parser->pos + 1].kind == TY_TOKEN_IDENTIFIER &&
        token_text_equals(&parser->tokens->items[parser->pos], "export")) {
        return native_parse_line_meta(parser, "export", out);
    }
    if (kind == TY_TOKEN_IDENTIFIER && (token_text_equals(&parser->tokens->items[parser->pos], "import") || token_text_equals(&parser->tokens->items[parser->pos], "from"))) return native_parse_line_meta(parser, "import", out);
    if (kind == TY_TOKEN_KW_IF) return native_parse_if(parser, out);
    if (kind == TY_TOKEN_KW_WHILE) return native_parse_while(parser, out);
    if (kind == TY_TOKEN_KW_FOR) return native_parse_for(parser, out);
    if (kind == TY_TOKEN_KW_WITH) return native_parse_with(parser, out);
    if (kind == TY_TOKEN_KW_TRY) return native_parse_try(parser, out);
    size_t line_end = ty_tokens_line_end(parser->tokens, parser->pos, parser->end);
    size_t guard_pos = native_find_top_kind(parser->tokens, parser->pos, line_end, TY_TOKEN_KW_IF);
    size_t unless_pos = native_find_top_kind(parser->tokens, parser->pos, line_end, TY_TOKEN_KW_UNLESS);
    if (unless_pos < guard_pos) guard_pos = unless_pos;
    size_t statement_end = guard_pos < line_end ? guard_pos : line_end;
    if (kind == TY_TOKEN_KW_RAISE || kind == TY_TOKEN_KW_YIELD || kind == TY_TOKEN_KW_RETURN) {
        TyTokenKind stmt_kind = kind;
        parser->pos++;
        TyValue value = ty_none();
        if (parser->pos >= statement_end && stmt_kind == TY_TOKEN_KW_RETURN) {
            if (ast_value_node("none", ty_none(), &value) != 0) return -1;
        } else if (native_parse_expr(parser, parser->pos, statement_end, &value) != 0) {
            return -1;
        }
        const char *node_kind = stmt_kind == TY_TOKEN_KW_RETURN ? "return" : (stmt_kind == TY_TOKEN_KW_RAISE ? "raise" : "yield");
        TyValue dict;
        if (ast_base(node_kind, &dict) != 0 || ast_set_owned(&dict, "value", value) != 0) {
            ty_value_free(&value); ty_value_free(&dict);
            return -1;
        }
        if (stmt_kind == TY_TOKEN_KW_YIELD && guard_pos < line_end) {
            native_record_failure(parser, guard_pos);
            ty_value_free(&dict);
            return -1;
        }
        return native_finish_statement_guard(parser, dict, guard_pos, line_end, out);
    }
    if (kind == TY_TOKEN_IDENTIFIER && token_text_equals(&parser->tokens->items[parser->pos], "pass")) {
        if (guard_pos < line_end) {
            native_record_failure(parser, guard_pos);
            return -1;
        }
        parser->pos++;
        TyValue none_expr = ty_none();
        TyValue statement = ty_none();
        if (ast_value_node("none", ty_none(), &none_expr) != 0) return -1;
        if (ast_base("expr", &statement) != 0) {
            ty_value_free(&none_expr);
            return -1;
        }
        if (ast_set_owned(&statement, "value", none_expr) != 0) {
            ty_value_free(&statement);
            return -1;
        }
        *out = statement;
        return 0;
    }
    if (kind == TY_TOKEN_KW_CONTINUE) {
        parser->pos++;
        TyValue statement = ty_none();
        if (ast_base("continue", &statement) != 0) return -1;
        return native_finish_statement_guard(parser, statement, guard_pos, line_end, out);
    }
    if (kind == TY_TOKEN_KW_BREAK) {
        parser->pos++;
        TyValue statement = ty_none();
        if (ast_base("break", &statement) != 0) return -1;
        return native_finish_statement_guard(parser, statement, guard_pos, line_end, out);
    }
    if (kind == TY_TOKEN_KW_DEL) {
        TyValue target = ty_none();
        if (native_parse_expr(parser, parser->pos + 1, statement_end, &target) != 0) return -1;
        const TyValue *target_kind = ty_dict_get_const(&target, "kind");
        const char *helper_name = NULL;
        const char *receiver_name = NULL;
        if (target_kind && target_kind->kind == TY_VALUE_STRING && target_kind->as.s->data && strcmp(target_kind->as.s->data, "index") == 0) {
            helper_name = "__tyrion_delete_index";
            receiver_name = "receiver";
        } else if (target_kind && target_kind->kind == TY_VALUE_STRING && target_kind->as.s->data && strcmp(target_kind->as.s->data, "slice") == 0) {
            helper_name = "__tyrion_delete_slice";
            receiver_name = "receiver";
        } else {
            ty_value_free(&target);
            native_record_failure(parser, parser->pos);
            return -1;
        }
        const TyValue *receiver = ty_dict_get_const(&target, receiver_name);
        TyValue callee = ty_none();
        TyValue args = ty_list();
        TyValue call = ty_none();
        TyValue statement = ty_none();
        if (!receiver || ast_var_node(ty_string_from_cstr(helper_name), &callee) != 0 ||
            ty_list_append(&args, ty_value_clone(receiver)) != 0) {
            ty_value_free(&target); ty_value_free(&callee); ty_value_free(&args);
            return -1;
        }
        const TyValue *first = ty_dict_get_const(&target, strcmp(helper_name, "__tyrion_delete_index") == 0 ? "index" : "start");
        if (!first || ty_list_append(&args, ty_value_clone(first)) != 0) {
            ty_value_free(&target); ty_value_free(&callee); ty_value_free(&args);
            return -1;
        }
        if (strcmp(helper_name, "__tyrion_delete_slice") == 0) {
            const TyValue *stop = ty_dict_get_const(&target, "stop");
            if (!stop || ty_list_append(&args, ty_value_clone(stop)) != 0) {
                ty_value_free(&target); ty_value_free(&callee); ty_value_free(&args);
                return -1;
            }
        }
        if (ast_call_node("call", callee, NULL, args, &call) != 0 ||
            native_assign_target_node(ty_value_clone(receiver), call, &statement) != 0) {
            ty_value_free(&target); ty_value_free(&callee); ty_value_free(&args); ty_value_free(&call); ty_value_free(&statement);
            return -1;
        }
        ty_value_free(&target);
        parser->pos = line_end;
        return native_finish_statement_guard(parser, statement, guard_pos, line_end, out);
    }
    size_t eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_EQ);
    size_t plus_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_PLUSEQ);
    size_t floor_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_FLOOREQ);
    size_t pow_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_POWEQ);
    size_t pipe_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_PIPEEQ);
    size_t amp_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_AMPEQ);
    size_t caret_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_CARETEQ);
    size_t lshift_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_LSHIFTEQ);
    size_t rshift_eq_pos = native_find_top_kind(parser->tokens, parser->pos, statement_end, TY_TOKEN_RSHIFTEQ);
    if (plus_eq_pos == statement_end) {
        for (size_t i = parser->pos; i + 1 < statement_end; i++) {
            if (parser->tokens->items[i].kind == TY_TOKEN_PLUS && parser->tokens->items[i + 1].kind == TY_TOKEN_EQ) {
                plus_eq_pos = i;
                break;
            }
        }
    }
    size_t assign_pos = eq_pos < plus_eq_pos ? eq_pos : plus_eq_pos;
    if (floor_eq_pos < assign_pos) assign_pos = floor_eq_pos;
    if (pow_eq_pos < assign_pos) assign_pos = pow_eq_pos;
    if (pipe_eq_pos < assign_pos) assign_pos = pipe_eq_pos;
    if (amp_eq_pos < assign_pos) assign_pos = amp_eq_pos;
    if (caret_eq_pos < assign_pos) assign_pos = caret_eq_pos;
    if (lshift_eq_pos < assign_pos) assign_pos = lshift_eq_pos;
    if (rshift_eq_pos < assign_pos) assign_pos = rshift_eq_pos;
    if (assign_pos < statement_end) {
        TyValue target = ty_none();
        size_t comma_pos = native_find_top_kind(parser->tokens, parser->pos, assign_pos, TY_TOKEN_COMMA);
        if (comma_pos < assign_pos &&
            (parser->tokens->items[parser->pos].kind == TY_TOKEN_IDENTIFIER ||
             parser->tokens->items[parser->pos].kind == TY_TOKEN_STAR)) {
            TyValue targets = ty_list();
            size_t i = parser->pos;
            while (i < assign_pos) {
                bool starred = false;
                if (parser->tokens->items[i].kind == TY_TOKEN_STAR) {
                    starred = true;
                    i++;
                }
                if (i >= assign_pos || parser->tokens->items[i].kind != TY_TOKEN_IDENTIFIER) {
                    ty_value_free(&targets);
                    return -1;
                }
                TyValue entry = ty_none();
                if (ast_base("unpack_target", &entry) != 0 ||
                    ast_set_owned(&entry, "name", ty_string_value(ty_string_copy(parser->tokens->items[i].lexeme, parser->tokens->items[i].len))) != 0 ||
                    ast_set_owned(&entry, "star", ty_bool(starred)) != 0 ||
                    ty_list_append(&targets, entry) != 0) {
                    ty_value_free(&entry); ty_value_free(&targets);
                    return -1;
                }
                i++;
                if (i < assign_pos && parser->tokens->items[i].kind == TY_TOKEN_COMMA) i++;
            }
            if (ast_base("unpack", &target) != 0 || ast_set_owned(&target, "targets", targets) != 0) {
                ty_value_free(&target); ty_value_free(&targets);
                return -1;
            }
        } else if (native_parse_expr(parser, parser->pos, assign_pos, &target) != 0) {
            return -1;
        }
        size_t rhs_start = assign_pos + 1;
        if (plus_eq_pos < statement_end && parser->tokens->items[plus_eq_pos].kind == TY_TOKEN_PLUS) rhs_start = assign_pos + 2;
        TyValue value = ty_none();
        if (native_parse_expr(parser, rhs_start, statement_end, &value) != 0) {
            ty_value_free(&target);
            return -1;
        }
        if (assign_pos == plus_eq_pos) {
            TyValue target_copy = ty_value_clone(&target);
            TyValue plus = ty_none();
            if (ast_binary_node("+", target_copy, value, &plus) != 0) {
                ty_value_free(&target);
                return -1;
            }
            value = plus;
        }
        if (assign_pos == floor_eq_pos) {
            TyValue target_copy = ty_value_clone(&target);
            TyValue floor_value = ty_none();
            if (ast_binary_node("//", target_copy, value, &floor_value) != 0) {
                ty_value_free(&target);
                return -1;
            }
            value = floor_value;
        }
        if (assign_pos == pow_eq_pos) {
            TyValue target_copy = ty_value_clone(&target);
            TyValue pow_value = ty_none();
            if (ast_binary_node("**", target_copy, value, &pow_value) != 0) {
                ty_value_free(&target);
                return -1;
            }
            value = pow_value;
        }
        if (assign_pos == pipe_eq_pos) {
            TyValue union_value = ty_none();
            TyValue target_copy = ty_value_clone(&target);
            if (ast_binary_node("|", target_copy, value, &union_value) != 0) {
                ty_value_free(&target); ty_value_free(&union_value);
                return -1;
            }
            value = union_value;
        }
        if (assign_pos == amp_eq_pos || assign_pos == caret_eq_pos ||
            assign_pos == lshift_eq_pos || assign_pos == rshift_eq_pos) {
            const char *operator_text = "&";
            if (assign_pos == caret_eq_pos) operator_text = "^";
            else if (assign_pos == lshift_eq_pos) operator_text = "<<";
            else if (assign_pos == rshift_eq_pos) operator_text = ">>";
            TyValue target_copy = ty_value_clone(&target);
            TyValue bitwise_value = ty_none();
            if (ast_binary_node(operator_text, target_copy, value, &bitwise_value) != 0) {
                ty_value_free(&target); ty_value_free(&bitwise_value);
                return -1;
            }
            value = bitwise_value;
        }
        TyValue statement = ty_none();
        const TyValue *target_kind = ty_dict_get_const(&target, "kind");
        if (target_kind && target_kind->kind == TY_VALUE_STRING && target_kind->as.s->data && strcmp(target_kind->as.s->data, "slice") == 0) {
            const TyValue *receiver = ty_dict_get_const(&target, "receiver");
            const TyValue *slice_start = ty_dict_get_const(&target, "start");
            const TyValue *slice_stop = ty_dict_get_const(&target, "stop");
            TyValue callee = ty_none();
            TyValue args = ty_list();
            TyValue call = ty_none();
            if (!receiver || !slice_start || !slice_stop || ast_var_node(ty_string_from_cstr("__tyrion_assign_slice"), &callee) != 0 ||
                ty_list_append(&args, ty_value_clone(receiver)) != 0 ||
                ty_list_append(&args, ty_value_clone(slice_start)) != 0 ||
                ty_list_append(&args, ty_value_clone(slice_stop)) != 0 ||
                ty_list_append(&args, value) != 0 ||
                ast_call_node("call", callee, NULL, args, &call) != 0 ||
                native_assign_target_node(ty_value_clone(receiver), call, &statement) != 0) {
                ty_value_free(&target); ty_value_free(&callee); ty_value_free(&args); ty_value_free(&call); ty_value_free(&statement);
                return -1;
            }
            ty_value_free(&target);
            return native_finish_statement_guard(parser, statement, guard_pos, line_end, out);
        }
        if (native_assign_target_node(target, value, &statement) != 0) return -1;
        return native_finish_statement_guard(parser, statement, guard_pos, line_end, out);
    }
    TyValue expr_value = ty_none();
    TyValue dict;
    if (native_parse_expr(parser, parser->pos, statement_end, &expr_value) != 0 || ast_base("expr", &dict) != 0) {
        ty_value_free(&expr_value);
        return -1;
    }
    if (ast_set_owned(&dict, "value", expr_value) != 0) {
        ty_value_free(&dict);
        return -1;
    }
    return native_finish_statement_guard(parser, dict, guard_pos, line_end, out);
}

static int eval_native_parse_program(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue token_value = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &token_value) != 0) return -1;
    TyTokenList tokens;
    char **owned_lexemes = NULL;
    size_t owned_count = 0;
    if (token_list_from_value(&token_value, &tokens, &owned_lexemes, &owned_count) != 0) {
        ty_value_free(&token_value);
        reconstructed_token_list_free(&tokens, owned_lexemes, owned_count);
        return -1;
    }
    NativeAstParser parser;
    parser.tokens = &tokens;
    parser.pos = 0;
    parser.end = tokens.len;
    parser.failure_pos = (size_t)-1;
    TyValue items = ty_none();
    int rc = native_parse_statement_list(&parser, TY_TOKEN_EOF, &items);
    TyValue program = ty_ast_record();
    if (rc == 0 &&
        (ast_set_string(&program, "kind", "program") != 0 ||
         ast_set_owned(&program, "items", items) != 0)) {
        rc = -1;
    }
    if (rc == 0) {
        const TyValue *program_items = ty_dict_get_const(&program, "items");
        for (size_t i = 0; program_items && i < program_items->as.list->len; i++) {
            const TyValue *item = &program_items->as.list->items[i];
            const TyValue *item_kind = item->kind == TY_VALUE_AST_RECORD ? ty_dict_get_const(item, "kind") : NULL;
            const TyValue *item_name = item->kind == TY_VALUE_AST_RECORD ? ty_dict_get_const(item, "name") : NULL;
            if (!item_kind || item_kind->kind != TY_VALUE_STRING ||
                item_kind->as.s->len != strlen("function") ||
                memcmp(item_kind->as.s->data, "function", strlen("function")) != 0 ||
                !item_name || item_name->kind != TY_VALUE_STRING || !item_name->as.s->data) {
                continue;
            }
            size_t key_len = strlen("@fn:") + item_name->as.s->len;
            char *key = (char *)malloc(key_len + 1);
            if (!key) { rc = -1; break; }
            memcpy(key, "@fn:", strlen("@fn:"));
            memcpy(key + strlen("@fn:"), item_name->as.s->data, item_name->as.s->len);
            key[key_len] = '\0';
            if (i > INT64_MAX || ty_dict_set(&program, key, ty_int((int64_t)i)) != 0) rc = -1;
            free(key);
            if (rc != 0) break;
        }
    }
    if (rc == 0 && (!ast_value_is_canonical(&program, 0) ||
                    ty_dict_set(&program, "@canonical", ty_bool(true)) != 0)) {
        rc = -1;
    }
    if (rc == 0) *out = program;
    else {
        size_t failure_pos = parser.failure_pos != (size_t)-1
            ? parser.failure_pos
            : (parser.pos < tokens.len ? parser.pos : (tokens.len > 0 ? tokens.len - 1u : 0u));
        const TyToken *failure = tokens.len > 0 ? &tokens.items[failure_pos] : NULL;
        char diagnostic[512];
        snprintf(
            diagnostic,
            sizeof(diagnostic),
            "parser rejected code=syntax-error;line=%zu;column=%zu;detail=%s",
            failure ? failure->line : 0u,
            failure ? failure->column : 0u,
            failure ? ty_token_kind_name(failure->kind) : "UNKNOWN"
        );
        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr(diagnostic)));
        ty_value_free(&items);
        ty_value_free(&program);
    }
    reconstructed_token_list_free(&tokens, owned_lexemes, owned_count);
    ty_value_free(&token_value);
    return rc;
}

static const TyValue *program_value_find_function_const(const TyValue *program, const TyValueString *name) {
    if (!program || program->kind != TY_VALUE_AST_RECORD || !name || !name->data) return NULL;
    const TyValue *items = ty_dict_get_const(program, "items");
    if (!items || items->kind != TY_VALUE_LIST) return NULL;
    size_t key_len = strlen("@fn:") + name->len;
    char *key = (char *)malloc(key_len + 1);
    if (!key) return NULL;
    memcpy(key, "@fn:", strlen("@fn:"));
    memcpy(key + strlen("@fn:"), name->data, name->len);
    key[key_len] = '\0';
    const TyValue *indexed = ty_dict_get_const(program, key);
    free(key);
    if (indexed && indexed->kind == TY_VALUE_INT && indexed->as.i >= 0 &&
        (uint64_t)indexed->as.i < items->as.list->len) {
        const TyValue *candidate = &items->as.list->items[(size_t)indexed->as.i];
        if (candidate->kind == TY_VALUE_AST_RECORD) return candidate;
        return NULL;
    }
    for (size_t i = 0; i < items->as.list->len; i++) {
        const TyValue *item = &items->as.list->items[i];
        if (!item || item->kind != TY_VALUE_AST_RECORD) continue;
        const TyValue *kind = ty_dict_get_const(item, "kind");
        const TyValue *item_name = ty_dict_get_const(item, "name");
        if (!kind || kind->kind != TY_VALUE_STRING ||
            !item_name || item_name->kind != TY_VALUE_STRING ||
            kind->as.s->len != strlen("function") ||
            memcmp(kind->as.s->data ? kind->as.s->data : "", "function", strlen("function")) != 0 ||
            item_name->as.s->len != name->len) {
            continue;
        }
        if (memcmp(item_name->as.s->data ? item_name->as.s->data : "", name->data, name->len) == 0) {
            return item;
        }
    }
    return NULL;
}

static bool ast_value_is_canonical(const TyValue *value, size_t depth) {
    if (!value || depth > 256) return false;
    if (value->kind == TY_VALUE_DICT) return false;
    if (value->kind == TY_VALUE_LIST) {
        for (size_t i = 0; i < value->as.list->len; i++) {
            if (!ast_value_is_canonical(&value->as.list->items[i], depth + 1)) return false;
        }
        return true;
    }
    if (value->kind != TY_VALUE_AST_RECORD) return true;
    const TyValue *kind = ty_dict_get_const(value, "kind");
    const TyValue *items = ty_dict_get_const(value, "items");
    if (!kind || kind->kind != TY_VALUE_STRING || !kind->as.s->data ||
        !items || items->kind != TY_VALUE_LIST) return false;
    for (size_t i = 0; i < value->as.dict->len; i++) {
        const TyValue *field = value->as.dict->items[i].value;
        if (!field || !ast_value_is_canonical(field, depth + 1)) return false;
    }
    return true;
}

static bool program_value_is_canonical(const TyValue *program) {
    if (!program || program->kind != TY_VALUE_AST_RECORD) return false;
    const TyValue *kind = ty_dict_get_const(program, "kind");
    const TyValue *items = ty_dict_get_const(program, "items");
    const TyValue *canonical = ty_dict_get_const(program, "@canonical");
    if (!kind || kind->kind != TY_VALUE_STRING || kind->as.s->len != strlen("program") ||
        memcmp(kind->as.s->data ? kind->as.s->data : "", "program", strlen("program")) != 0 ||
        !items || items->kind != TY_VALUE_LIST ||
        !canonical || canonical->kind != TY_VALUE_BOOL || !canonical->as.b) return false;
    return true;
}

static int eval_native_program_has_function(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyValue program = ty_none();
    TyValue name = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &program) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &name) != 0) {
        ty_value_free(&program);
        ty_value_free(&name);
        return -1;
    }
    if (!program_value_is_canonical(&program) || name.kind != TY_VALUE_STRING) {
        ty_value_free(&program);
        ty_value_free(&name);
        return -1;
    }
    bool found = program_value_find_function_const(&program, name.as.s) != NULL;
    ty_value_free(&program);
    ty_value_free(&name);
    *out = ty_bool(found);
    return 0;
}

static int eval_native_program_find_function(const TyExpr *expr, TyFrame *frame, TyValue *out, bool none_on_missing) {
    TyValue program = ty_none();
    TyValue name = ty_none();
    if (ty_eval_expr(expr->children.items[0], frame, &program) != 0 ||
        ty_eval_expr(expr->children.items[1], frame, &name) != 0) {
        ty_value_free(&program);
        ty_value_free(&name);
        return -1;
    }
    if (!program_value_is_canonical(&program) || name.kind != TY_VALUE_STRING) {
        ty_value_free(&program);
        ty_value_free(&name);
        return -1;
    }
    const TyValue *found = NULL;
    if (name.kind == TY_VALUE_STRING) {
        found = program_value_find_function_const(&program, name.as.s);
    }
    if (found) {
        *out = ty_value_retain(found);
        ty_value_free(&program);
        ty_value_free(&name);
        return 0;
    }
    ty_value_free(&program);
    ty_value_free(&name);
    if (none_on_missing) {
        *out = ty_none();
        return 0;
    }
    return -1;
}

static int invoke_lambda_value(const TyValue *callable, TyFrame *frame, TyValue *args, size_t argc, TyValue *out) {
    if (!callable || callable->kind != TY_VALUE_LAMBDA || !frame || !out || argc != 1) return -1;
    TyFrame lambda_frame;
    ty_frame_init(&lambda_frame, frame->globals);
    lambda_frame.context = frame->context;
    char param[256];
    if (callable->as.lambda.param.len + 1 > sizeof(param)) {
        ty_frame_free(&lambda_frame);
        return -1;
    }
    memcpy(param, callable->as.lambda.param.data, callable->as.lambda.param.len);
    param[callable->as.lambda.param.len] = '\0';
    TyValue argument = ty_value_retain(&args[0]);
    if (args[0].kind != TY_VALUE_NONE && argument.kind == TY_VALUE_NONE) {
        ty_frame_free(&lambda_frame);
        return -1;
    }
    if (ty_frame_set_local(&lambda_frame, param, argument) != 0) {
        ty_frame_free(&lambda_frame);
        return -1;
    }
    int rc = ty_eval_expr(callable->as.lambda.body, &lambda_frame, out);
    ty_frame_free(&lambda_frame);
    return rc;
}

static int invoke_callable_expr(const TyExpr *callable_expr, TyFrame *frame, TyValue *args, size_t argc, TyValue *out) {
    if (!callable_expr || !frame || !out) return -1;
    if (callable_expr->kind == TY_EXPR_LAMBDA) {
        TyValue callable = ty_none();
        if (ty_eval_expr(callable_expr, frame, &callable) != 0) return -1;
        int rc = invoke_lambda_value(&callable, frame, args, argc, out);
        ty_value_free(&callable);
        return rc;
    }
    char name[256];
    if (!expr_var_name_copy(callable_expr, name, sizeof(name))) return -1;
    const TyValue *bound = ty_frame_lookup_const(frame, name);
    if (bound && bound->kind == TY_VALUE_LAMBDA) return invoke_lambda_value(bound, frame, args, argc, out);
    if (frame->context && frame->context->program && ty_program_find_function(frame->context->program, name)) {
        return execute_function_with_args(frame->context, name, args, argc, out);
    }
    return -1;
}

static int eval_call(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    TyEvalContext *context = frame ? frame->context : NULL;
    if (expr_var_name_is(expr->left, "filter") && expr->children.len == 2 &&
        context && context->tokens && context->program && context->statements) {
        const TyExpr *callback_expr = expr->children.items[0];
        TyValue iterable = ty_none();
        if (ty_eval_expr(expr->children.items[1], frame, &iterable) != 0 || iterable.kind != TY_VALUE_LIST) {
            ty_value_free(&iterable);
            return -1;
        }
        bool callback_none = callback_expr->kind == TY_EXPR_NONE;
        TyValue result = ty_list();
        for (size_t i = 0; i < iterable.as.list->len; i++) {
            bool keep = false;
            if (callback_none) {
                keep = ty_value_truthy(&iterable.as.list->items[i]);
            } else {
                TyValue argument = ty_value_clone(&iterable.as.list->items[i]);
                TyValue selected = ty_none();
                int rc = invoke_callable_expr(callback_expr, frame, &argument, 1, &selected);
                ty_value_free(&argument);
                if (rc != 0) { ty_value_free(&selected); ty_value_free(&iterable); ty_value_free(&result); return -1; }
                keep = ty_value_truthy(&selected);
                ty_value_free(&selected);
            }
            if (keep && ty_list_append(&result, ty_value_clone(&iterable.as.list->items[i])) != 0) {
                ty_value_free(&iterable); ty_value_free(&result); return -1;
            }
        }
        ty_value_free(&iterable);
        *out = result;
        return 0;
    }
    if (expr_var_name_is(expr->left, "map") && expr->children.len >= 2 &&
        context && context->tokens && context->program && context->statements) {
        const TyExpr *callback_expr = expr->children.items[0];
        TyValue *sources = NULL;
        size_t source_count = 0;
        size_t source_cap = 0;
        for (size_t i = 1; i < expr->children.len; i++) {
            TyValue value = ty_none();
            const TyExpr *child = expr->children.items[i];
            if (ty_eval_expr(child->kind == TY_EXPR_STARRED ? child->left : child, frame, &value) != 0) {
                for (size_t j = 0; j < source_count; j++) ty_value_free(&sources[j]);
                free(sources);
                return -1;
            }
            if (child->kind == TY_EXPR_STARRED) {
                if (value.kind != TY_VALUE_LIST) { ty_value_free(&value); goto map_fail; }
                for (size_t j = 0; j < value.as.list->len; j++) {
                    if (source_count == source_cap) {
                        size_t next = source_cap == 0 ? 4 : source_cap * 2;
                        TyValue *grown = (TyValue *)realloc(sources, next * sizeof(TyValue));
                        if (!grown) { ty_value_free(&value); goto map_fail; }
                        sources = grown; source_cap = next;
                    }
                    sources[source_count++] = ty_value_clone(&value.as.list->items[j]);
                }
                ty_value_free(&value);
            } else {
                if (source_count == source_cap) {
                    size_t next = source_cap == 0 ? 4 : source_cap * 2;
                    TyValue *grown = (TyValue *)realloc(sources, next * sizeof(TyValue));
                    if (!grown) { ty_value_free(&value); goto map_fail; }
                    sources = grown; source_cap = next;
                }
                sources[source_count++] = value;
            }
        }
        if (source_count == 0) goto map_fail;
        size_t limit = SIZE_MAX;
        for (size_t i = 0; i < source_count; i++) {
            if (sources[i].kind != TY_VALUE_LIST) goto map_fail;
            if (sources[i].as.list->len < limit) limit = sources[i].as.list->len;
        }
        TyValue result = ty_list();
        for (size_t row = 0; row < limit; row++) {
            TyValue *args = (TyValue *)calloc(source_count, sizeof(TyValue));
            if (!args) { ty_value_free(&result); goto map_fail; }
            for (size_t i = 0; i < source_count; i++) args[i] = ty_value_clone(&sources[i].as.list->items[row]);
            TyValue mapped = ty_none();
            int rc = invoke_callable_expr(callback_expr, frame, args, source_count, &mapped);
            for (size_t i = 0; i < source_count; i++) ty_value_free(&args[i]);
            free(args);
            if (rc != 0 || ty_list_append(&result, mapped) != 0) { ty_value_free(&mapped); ty_value_free(&result); goto map_fail; }
        }
        for (size_t i = 0; i < source_count; i++) ty_value_free(&sources[i]);
        free(sources);
        *out = result;
        return 0;
map_fail:
        for (size_t i = 0; i < source_count; i++) ty_value_free(&sources[i]);
        free(sources);
        return -1;
    }
    if (expr_var_name_is(expr->left, "__tyrion_dict_union") && expr->children.len == 2) {
        TyValue left = ty_none();
        TyValue right = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &left) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &right) != 0 ||
            ((left.kind != TY_VALUE_DICT || right.kind != TY_VALUE_DICT) &&
             (left.kind != TY_VALUE_INT || right.kind != TY_VALUE_INT))) {
            ty_value_free(&left); ty_value_free(&right); return -1;
        }
        if (left.kind == TY_VALUE_INT && right.kind == TY_VALUE_INT) {
            *out = ty_int(left.as.i | right.as.i);
            ty_value_free(&left); ty_value_free(&right);
            return 0;
        }
        TyValue result = ty_dict();
        for (size_t pass = 0; pass < 2; pass++) {
            TyValue *source = pass == 0 ? &left : &right;
            for (size_t i = 0; i < source->as.dict->len; i++) {
                TyDictEntry *entry = &source->as.dict->items[i];
                if (ty_dict_set(&result, entry->key.data, ty_value_clone(entry->value)) != 0) {
                    ty_value_free(&left); ty_value_free(&right); ty_value_free(&result); return -1;
                }
            }
        }
        ty_value_free(&left); ty_value_free(&right); *out = result; return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_dict_fromkeys") &&
        (expr->children.len == 1 || expr->children.len == 2)) {
        TyValue keys = ty_none();
        TyValue value = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &keys) != 0) { ty_value_free(&keys); return -1; }
        if (expr->children.len == 2 && ty_eval_expr(expr->children.items[1], frame, &value) != 0) { ty_value_free(&keys); ty_value_free(&value); return -1; }
        TyValue result = ty_dict();
        if (keys.kind == TY_VALUE_LIST) {
            for (size_t i = 0; i < keys.as.list->len; i++) {
                if (keys.as.list->items[i].kind != TY_VALUE_STRING || ty_dict_set(&result, keys.as.list->items[i].as.s->data, ty_value_clone(&value)) != 0) { ty_value_free(&keys); ty_value_free(&value); ty_value_free(&result); return -1; }
            }
        }
        ty_value_free(&keys); ty_value_free(&value); *out = result; return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_ast_builder_create") && expr->children.len == 0) {
        *out = ty_ast_builder_value();
        return out->kind == TY_VALUE_AST_BUILDER ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_cache_encode") && expr->children.len == 1) {
        TyValue value = ty_none();
        TyString encoded;
        if (getenv("TYRION_AST_CACHE_STATS")) fprintf(stderr, "ast-cache encode\n");
        if (ty_eval_expr(expr->children.items[0], frame, &value) != 0 || ty_cache_encode_value(&value, &encoded) != 0) {
            ty_value_free(&value);
            return -1;
        }
        ty_value_free(&value);
        *out = ty_string_value(encoded);
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_cache_decode") && expr->children.len == 1) {
        TyValue value = ty_none();
        TyValue decoded = ty_none();
        if (getenv("TYRION_AST_CACHE_STATS")) fprintf(stderr, "ast-cache decode\n");
        TyString encoded = value_string_span(&value);
        if (ty_eval_expr(expr->children.items[0], frame, &value) != 0 || value.kind != TY_VALUE_STRING ||
            (encoded = value_string_span(&value), ty_cache_decode_value(&encoded, &decoded) != 0)) {
            ty_value_free(&value);
            ty_value_free(&decoded);
            return -1;
        }
        ty_value_free(&value);
        *out = decoded;
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_ast_builder_len") && expr->children.len == 2) {
        TyValue builder = ty_none();
        TyValue lane = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &lane) != 0 ||
            lane.kind != TY_VALUE_INT) {
            ty_value_free(&builder);
            ty_value_free(&lane);
            return -1;
        }
        int64_t length = ty_ast_builder_len(&builder, lane.as.i);
        ty_value_free(&builder);
        ty_value_free(&lane);
        if (length < 0) return -1;
        *out = ty_int(length);
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_ast_builder_append") && expr->children.len == 3) {
        TyValue builder = ty_none();
        TyValue lane = ty_none();
        TyValue item = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &lane) != 0 ||
            ty_eval_expr(expr->children.items[2], frame, &item) != 0 ||
            lane.kind != TY_VALUE_INT ||
            ty_ast_builder_append(&builder, lane.as.i, &item) != 0) {
            ty_value_free(&builder);
            ty_value_free(&lane);
            ty_value_free(&item);
            return -1;
        }
        ty_value_free(&builder);
        ty_value_free(&lane);
        ty_value_free(&item);
        *out = ty_none();
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_ast_builder_get") && expr->children.len == 3) {
        TyValue builder = ty_none();
        TyValue lane = ty_none();
        TyValue index = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &lane) != 0 ||
            ty_eval_expr(expr->children.items[2], frame, &index) != 0 ||
            lane.kind != TY_VALUE_INT || index.kind != TY_VALUE_INT) {
            ty_value_free(&builder);
            ty_value_free(&lane);
            ty_value_free(&index);
            return -1;
        }
        *out = ty_ast_builder_get(&builder, lane.as.i, index.as.i);
        ty_value_free(&builder);
        ty_value_free(&lane);
        ty_value_free(&index);
        return out->kind != TY_VALUE_NONE ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_token_builder_count") && expr->children.len == 1) {
        TyValue builder = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0) return -1;
        int64_t length = ty_ast_builder_token_count(&builder);
        ty_value_free(&builder);
        if (length < 0) return -1;
        *out = ty_int(length);
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_token_builder_append") && expr->children.len == 5) {
        TyValue builder = ty_none();
        TyValue kind = ty_none();
        TyValue text = ty_none();
        TyValue line = ty_none();
        TyValue column = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &kind) != 0 ||
            ty_eval_expr(expr->children.items[2], frame, &text) != 0 ||
            ty_eval_expr(expr->children.items[3], frame, &line) != 0 ||
            ty_eval_expr(expr->children.items[4], frame, &column) != 0 ||
            line.kind != TY_VALUE_INT || column.kind != TY_VALUE_INT ||
            ty_ast_builder_token_append(&builder, &kind, &text, line.as.i, column.as.i) != 0) {
            ty_value_free(&builder);
            ty_value_free(&kind);
            ty_value_free(&text);
            ty_value_free(&line);
            ty_value_free(&column);
            return -1;
        }
        ty_value_free(&builder);
        ty_value_free(&kind);
        ty_value_free(&text);
        ty_value_free(&line);
        ty_value_free(&column);
        *out = ty_none();
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_token_builder_field") && expr->children.len == 3) {
        TyValue builder = ty_none();
        TyValue index = ty_none();
        TyValue field = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &index) != 0 ||
            ty_eval_expr(expr->children.items[2], frame, &field) != 0 ||
            index.kind != TY_VALUE_INT || field.kind != TY_VALUE_STRING) {
            ty_value_free(&builder);
            ty_value_free(&index);
            ty_value_free(&field);
            return -1;
        }
        *out = ty_ast_builder_token_field(
            &builder,
            index.as.i,
            field.as.s->data ? field.as.s->data : ""
        );
        ty_value_free(&builder);
        ty_value_free(&index);
        ty_value_free(&field);
        return out->kind != TY_VALUE_NONE ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_ast_builder_finish") && expr->children.len == 1) {
        TyValue builder = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &builder) != 0) return -1;
        *out = ty_ast_builder_finish(&builder);
        ty_value_free(&builder);
        return out->kind == TY_VALUE_LIST ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "__tyrion_run_tool") && expr->children.len == 2) {
        return eval_run_tool(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_link") && expr->children.len == 3) {
        return eval_native_link(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "asm_writer_open") && expr->children.len == 1) {
        TyValue path_value = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &path_value) != 0) return -1;
        TyString path = value_to_string(&path_value);
        ty_value_free(&path_value);
        TyString diagnostic_path = ty_string_copy(path.data, path.len);
        *out = ty_writer_open(path);
        if (out->kind != TY_VALUE_WRITER) {
            pending_compiler_file_failure(frame ? frame->context : NULL, "write-failed", &diagnostic_path);
            ty_string_free(&diagnostic_path);
            return -1;
        }
        ty_string_free(&diagnostic_path);
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_open_memory") && expr->children.len == 0) {
        *out = ty_writer_open_memory();
        return out->kind == TY_VALUE_WRITER ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "asm_writer_append") && expr->children.len == 2) {
        TyValue writer = ty_none();
        TyValue text_value = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &text_value) != 0) {
            ty_value_free(&writer);
            ty_value_free(&text_value);
            return -1;
        }
        /*
         * The Tyrion source fallback defines asm_writer_append as `out +
         * text`. Keep that behavior for memoryless seed-time emitter calls;
         * production compiler builds pass a TY_VALUE_WRITER and stream below.
         */
        if (writer.kind == TY_VALUE_STRING) {
            return eval_binary(frame ? frame->context : NULL, TY_TOKEN_PLUS, writer, text_value, out);
        }
        TyString text = value_to_string(&text_value);
        ty_value_free(&text_value);
        int rc = ty_writer_append(&writer, text);
        ty_string_free(&text);
        if (rc != 0) {
            ty_value_free(&writer);
            return -1;
        }
        *out = writer;
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_close") && expr->children.len == 1) {
        TyValue writer = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0) return -1;
        int rc = ty_writer_close(&writer);
        ty_value_free(&writer);
        *out = ty_bool(rc == 0);
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_bytes") && expr->children.len == 1) {
        TyValue writer = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0) return -1;
        size_t bytes = ty_writer_bytes(&writer);
        ty_value_free(&writer);
        if (bytes > INT64_MAX) return -1;
        *out = ty_int((int64_t)bytes);
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_text") && expr->children.len == 1) {
        TyValue writer = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0) return -1;
        TyString text = ty_writer_text(&writer);
        ty_value_free(&writer);
        if (!text.data) return -1;
        *out = ty_string_value(text);
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_set_backend") && expr->children.len == 2) {
        TyValue writer = ty_none();
        TyValue backend_value = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &backend_value) != 0) {
            ty_value_free(&writer);
            ty_value_free(&backend_value);
            return -1;
        }
        TyString backend = value_to_string(&backend_value);
        ty_value_free(&backend_value);
        bool enabled = backend.data && backend.len == 12 &&
                       memcmp(backend.data, "linux-x86_64", 12) == 0;
        ty_string_free(&backend);
        if (ty_writer_set_x86_backend(&writer, enabled) != 0) {
            ty_value_free(&writer);
            return -1;
        }
        *out = writer;
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_is_x86") && expr->children.len == 1) {
        TyValue writer = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0) return -1;
        bool enabled = ty_writer_is_x86_backend(&writer);
        ty_value_free(&writer);
        *out = ty_bool(enabled);
        return 0;
    }
    if (expr_var_name_is(expr->left, "asm_writer_chunks") && expr->children.len == 2) {
        TyValue writer = ty_none();
        TyValue size_value = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &writer) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &size_value) != 0) {
            ty_value_free(&writer);
            ty_value_free(&size_value);
            return -1;
        }
        if (size_value.kind != TY_VALUE_INT || size_value.as.i <= 0 || (uint64_t)size_value.as.i > SIZE_MAX) {
            ty_value_free(&writer);
            ty_value_free(&size_value);
            return -1;
        }
        size_t chunk_size = (size_t)size_value.as.i;
        ty_value_free(&size_value);
        int rc = ty_writer_chunks(&writer, chunk_size, out);
        ty_value_free(&writer);
        return rc;
    }
    if (expr_var_name_is(expr->left, "lex") && expr->children.len == 1) {
        return eval_native_lex(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "token") && expr->children.len == 4) {
        return eval_native_token_record(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "ast_record") && expr->children.len == 1) {
        return eval_native_ast_record(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "parse_program") && expr->children.len == 1) {
        return eval_native_parse_program(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "program_has_function") && expr->children.len == 2) {
        return eval_native_program_has_function(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "program_find_function") && expr->children.len == 2) {
        return eval_native_program_find_function(expr, frame, out, false);
    }
    if (expr_var_name_is(expr->left, "program_find_function_or_none") && expr->children.len == 2) {
        return eval_native_program_find_function(expr, frame, out, true);
    }
    if (expr_var_name_is(expr->left, "rand") && expr->children.len == 0) {
        *out = ty_float((double)rand() / (double)RAND_MAX);
        return 0;
    }
    if (expr_var_name_is(expr->left, "rand_u64") && expr->children.len == 0) {
        uint64_t hi = (uint64_t)(unsigned int)rand();
        uint64_t lo = (uint64_t)(unsigned int)rand();
        *out = ty_int((int64_t)((hi << 32) ^ lo));
        return 0;
    }
    if (expr_var_name_is(expr->left, "rand_int") && expr->children.len == 1) {
        TyValue limit = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &limit) != 0 || limit.kind != TY_VALUE_INT) {
            ty_value_free(&limit);
            return -1;
        }
        int64_t n = limit.as.i <= 0 ? 1 : limit.as.i;
        *out = ty_int((int64_t)(rand() % n));
        ty_value_free(&limit);
        return 0;
    }
    if (expr_var_name_is(expr->left, "rand_bool") && expr->children.len == 0) {
        *out = ty_bool((rand() & 1) != 0);
        return 0;
    }
    if (expr_var_name_is(expr->left, "rand_hex") && expr->children.len == 1) {
        TyValue count = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &count) != 0 || count.kind != TY_VALUE_INT || count.as.i < 0) {
            ty_value_free(&count);
            return -1;
        }
        size_t n = (size_t)count.as.i;
        char *buf = (char *)malloc(n + 1u);
        if (!buf) {
            ty_value_free(&count);
            return -1;
        }
        const char *hex = "0123456789abcdef";
        for (size_t i = 0; i < n; i++) buf[i] = hex[rand() & 15];
        buf[n] = '\0';
        TyString s;
        s.data = buf;
        s.len = n;
        *out = ty_string_value(s);
        ty_value_free(&count);
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_host_load") && expr->children.len == 1) {
        TyValue name = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &name) != 0) return -1;
        TyString path = value_to_string(&name);
        ty_value_free(&name);
        if (!path.data) return -1;
        TyExtHandle *handle = ty_ext_load(path.data);
        ty_string_free(&path);
        if (!handle) return -1;
        *out = ty_none();
        out->kind = TY_VALUE_EXT;
        out->as.ext = handle;
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_host_unload") && expr->children.len == 1) {
        TyValue handle = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &handle) != 0) return -1;
        if (handle.kind != TY_VALUE_EXT) {
            ty_value_free(&handle);
            return -1;
        }
        ty_value_free(&handle);
        *out = ty_none();
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_host_call") && expr->children.len == 3) {
        TyValue handle = ty_none();
        TyValue op = ty_none();
        TyValue payload = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &handle) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &op) != 0 ||
            ty_eval_expr(expr->children.items[2], frame, &payload) != 0) {
            ty_value_free(&handle);
            ty_value_free(&op);
            ty_value_free(&payload);
            return -1;
        }
        TyString op_text = value_to_string(&op);
        TyString payload_text = value_to_string(&payload);
        ty_value_free(&op);
        ty_value_free(&payload);
        if (handle.kind != TY_VALUE_EXT || !op_text.data || !payload_text.data) {
            ty_value_free(&handle);
            ty_string_free(&op_text);
            ty_string_free(&payload_text);
            return -1;
        }
        char *result = ty_ext_call(handle.as.ext, op_text.data, payload_text.data);
        ty_value_free(&handle);
        ty_string_free(&payload_text);
        ty_string_free(&op_text);
        if (!result) return -1;
        *out = ty_string_value(ty_string_from_cstr(result));
        free(result);
        return 0;
    }
    if (expr_var_name_is(expr->left, "std_io_getenv_text") && expr->children.len == 1) {
        TyValue name = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &name) != 0) return -1;
        TyString key = value_to_string(&name);
        ty_value_free(&name);
        if (!key.data) return -1;
        const char *value = getenv(key.data);
        ty_string_free(&key);
        *out = ty_string_value(ty_string_from_cstr(value ? value : ""));
        return 0;
    }
    if (expr_var_name_is(expr->left, "std_ext_decl_str_v1") && expr->children.len == 6) {
        TyValue binding = ty_object_value(ty_string_from_cstr("std.ExtBinding"));
        if (binding.kind != TY_VALUE_OBJECT) return -1;
        const char *fields[] = {"binding_name", "extension_name", "library_path", "symbol"};
        for (size_t i = 0; i < 4; i++) {
            TyValue value = ty_none();
            if (ty_eval_expr(expr->children.items[i], frame, &value) != 0) {
                ty_value_free(&binding);
                return -1;
            }
            ty_object_attr_set(&binding, fields[i], value);
        }
        TyValue major = ty_none();
        TyValue minor = ty_none();
        if (ty_eval_expr(expr->children.items[4], frame, &major) != 0 ||
            ty_eval_expr(expr->children.items[5], frame, &minor) != 0) {
            ty_value_free(&major);
            ty_value_free(&minor);
            ty_value_free(&binding);
            return -1;
        }
        ty_object_attr_set(&binding, "abi_major", major);
        ty_object_attr_set(&binding, "abi_minor", minor);
        *out = binding;
        return 0;
    }
    if (expr_var_name_is(expr->left, "std_ext_load_binding_v1") && expr->children.len == 1) {
        TyValue binding = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &binding) != 0) return -1;
        const TyValue *path = object_class_is(&binding, "std.ExtBinding") ? ty_object_attr_get_const(&binding, "library_path") : NULL;
        const TyValue *symbol = object_class_is(&binding, "std.ExtBinding") ? ty_object_attr_get_const(&binding, "symbol") : NULL;
        TyString path_text = path ? value_to_string(path) : ty_string_from_cstr("");
        TyString symbol_text = symbol ? value_to_string(symbol) : ty_string_from_cstr("");
        ty_value_free(&binding);
        if (!path_text.data || !symbol_text.data) {
            ty_string_free(&path_text);
            ty_string_free(&symbol_text);
            return -1;
        }
        TyExtHandle *handle = ty_ext_load_symbol(path_text.data, symbol_text.data);
        ty_string_free(&path_text);
        ty_string_free(&symbol_text);
        if (!handle) return -1;
        *out = ty_none();
        out->kind = TY_VALUE_EXT;
        out->as.ext = handle;
        return 0;
    }
    if (expr_var_name_is(expr->left, "std_ext_call_binding_str_v1") && expr->children.len == 2) {
        TyValue binding = ty_none();
        TyValue payload = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &binding) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &payload) != 0) {
            ty_value_free(&binding);
            ty_value_free(&payload);
            return -1;
        }
        TyString payload_text = value_to_string(&payload);
        ty_value_free(&payload);
        if (binding.kind != TY_VALUE_EXT || !payload_text.data) {
            ty_value_free(&binding);
            ty_string_free(&payload_text);
            return -1;
        }
        char *result = ty_ext_call(binding.as.ext, "", payload_text.data);
        ty_value_free(&binding);
        ty_string_free(&payload_text);
        if (!result) return -1;
        *out = ty_string_value(ty_string_from_cstr(result));
        free(result);
        return 0;
    }
    if ((expr_var_name_is(expr->left, "__tyrion_native_tcp_connect") || expr_var_name_is(expr->left, "std_io_tcp_connect")) &&
        expr->children.len == 3) {
        return eval_tcp_connect(expr, frame, out);
    }
    if ((expr_var_name_is(expr->left, "__tyrion_native_tcp_write") || expr_var_name_is(expr->left, "std_io_tcp_write")) &&
        expr->children.len == 3) {
        return eval_tcp_write(expr, frame, out);
    }
    if ((expr_var_name_is(expr->left, "__tyrion_native_tcp_read") || expr_var_name_is(expr->left, "std_io_tcp_read")) &&
        expr->children.len == 3) {
        return eval_tcp_read(expr, frame, out);
    }
    if ((expr_var_name_is(expr->left, "__tyrion_native_tcp_close") || expr_var_name_is(expr->left, "std_io_tcp_close")) &&
        expr->children.len == 1) {
        return eval_tcp_close(expr, frame, out);
    }
    if (expr_var_name_is(expr->left, "input")) {
        for (size_t i = 0; i < expr->children.len; i++) {
            if (expr->children.items[i] && expr->children.items[i]->kind == TY_EXPR_KWARG) {
                pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: input() takes no keyword arguments")));
                return -1;
            }
        }
        if (expr->children.len > 1) {
            char diagnostic[128];
            snprintf(diagnostic, sizeof(diagnostic), "TypeError: input expected at most 1 argument, got %zu", expr->children.len);
            pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr(diagnostic)));
            return -1;
        }
        if (expr->children.len == 1) {
            TyValue prompt = ty_none();
            if (ty_eval_expr(expr->children.items[0], frame, &prompt) != 0) return -1;
            TyString prompt_text = value_to_string(&prompt);
            ty_value_free(&prompt);
            if (!prompt_text.data) return -1;
            fwrite(prompt_text.data, 1, prompt_text.len, stdout);
            ty_string_free(&prompt_text);
        }
        fflush(stdout);
        char *line = NULL;
        size_t capacity = 0;
        ssize_t length = getline(&line, &capacity, stdin);
        if (length < 0) {
            free(line);
            pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("EOFError: EOF when reading a line")));
            return -1;
        }
        if (length > 0 && line[length - 1] == '\n') length--;
        *out = ty_string_value(ty_string_copy(line, (size_t)length));
        free(line);
        return out->kind == TY_VALUE_STRING && out->as.s->data ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "print")) {
        TyString separator = ty_string_from_cstr(" ");
        TyString ending = ty_string_from_cstr("\n");
        TyValue output = ty_none();
        bool seen_sep = false;
        bool seen_end = false;
        bool seen_file = false;
        bool seen_flush = false;
        bool flush_output = false;
        const TyExpr *file_expr = NULL;
        TyString *parts = NULL;
        size_t part_count = 0;
        size_t part_capacity = 0;
        int rc = 0;
        for (size_t i = 0; i < expr->children.len && rc == 0; i++) {
            const TyExpr *child = expr->children.items[i];
            TyValue value = ty_none();
            if (expr_kind_is_kwarg(child)) {
                if (expr_kwarg_name_is(child, "sep")) {
                    if (seen_sep) {
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: print() got multiple values for keyword argument 'sep'")));
                        rc = -1;
                    }
                    seen_sep = true;
                    if (rc == 0 && ty_eval_expr(child->left, frame, &value) != 0) rc = -1;
                    if (rc == 0 && value.kind != TY_VALUE_NONE && value.kind != TY_VALUE_STRING) {
                        char diagnostic[128];
                        snprintf(diagnostic, sizeof(diagnostic), "TypeError: sep must be None or a string, not %s", ty_value_type_name(&value));
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr(diagnostic)));
                        rc = -1;
                    } else if (rc == 0 && value.kind == TY_VALUE_STRING) {
                        ty_string_free(&separator);
                        separator = ty_string_copy(value.as.s->data, value.as.s->len);
                    }
                } else if (expr_kwarg_name_is(child, "end")) {
                    if (seen_end) {
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: print() got multiple values for keyword argument 'end'")));
                        rc = -1;
                    }
                    seen_end = true;
                    if (rc == 0 && ty_eval_expr(child->left, frame, &value) != 0) rc = -1;
                    if (rc == 0 && value.kind != TY_VALUE_NONE && value.kind != TY_VALUE_STRING) {
                        char diagnostic[128];
                        snprintf(diagnostic, sizeof(diagnostic), "TypeError: end must be None or a string, not %s", ty_value_type_name(&value));
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr(diagnostic)));
                        rc = -1;
                    } else if (rc == 0 && value.kind == TY_VALUE_STRING) {
                        ty_string_free(&ending);
                        ending = ty_string_copy(value.as.s->data, value.as.s->len);
                    }
                } else if (expr_kwarg_name_is(child, "file")) {
                    if (seen_file) {
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: print() got multiple values for keyword argument 'file'")));
                        rc = -1;
                    }
                    seen_file = true;
                    if (rc == 0 && ty_eval_expr(child->left, frame, &value) != 0) rc = -1;
                    if (rc == 0 && value.kind != TY_VALUE_NONE && value.kind != TY_VALUE_FILE) {
                        char diagnostic[160];
                        snprintf(diagnostic, sizeof(diagnostic), "AttributeError: '%s' object has no attribute 'write'", ty_value_type_name(&value));
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr(diagnostic)));
                        rc = -1;
                    } else if (rc == 0) {
                        ty_value_free(&output);
                        output = ty_value_clone(&value);
                        file_expr = child->left;
                    }
                } else if (expr_kwarg_name_is(child, "flush")) {
                    if (seen_flush) {
                        pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: print() got multiple values for keyword argument 'flush'")));
                        rc = -1;
                    }
                    seen_flush = true;
                    if (rc == 0 && ty_eval_expr(child->left, frame, &value) != 0) rc = -1;
                    if (rc == 0) flush_output = ty_value_truthy(&value);
                } else {
                    char diagnostic[160];
                    snprintf(diagnostic, sizeof(diagnostic), "TypeError: print() got an unexpected keyword argument '%.*s'", (int)child->text.len, child->text.data ? child->text.data : "");
                    pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr(diagnostic)));
                    rc = -1;
                }
            } else {
                if (ty_eval_expr(child, frame, &value) != 0) rc = -1;
                if (rc == 0) {
                    TyString text = value_to_string(&value);
                    if (!text.data) {
                        ty_string_free(&text);
                        rc = -1;
                    } else {
                        if (part_count == part_capacity) {
                            size_t next = part_capacity == 0 ? 4 : part_capacity * 2;
                            TyString *grown = next < part_capacity ? NULL : (TyString *)realloc(parts, next * sizeof(TyString));
                            if (!grown) {
                                ty_string_free(&text);
                                rc = -1;
                            } else {
                                parts = grown;
                                part_capacity = next;
                            }
                        }
                        if (rc == 0) parts[part_count++] = text;
                    }
                }
            }
            ty_value_free(&value);
        }
        if (rc == 0) {
            size_t total = ending.len;
            if (part_count > 1) total += (part_count - 1) * separator.len;
            for (size_t i = 0; i < part_count; i++) total += parts[i].len;
            char *buffer = (char *)malloc(total + 1u);
            if (!buffer) rc = -1;
            else {
                size_t offset = 0;
                for (size_t i = 0; i < part_count; i++) {
                    if (i > 0) {
                        memcpy(buffer + offset, separator.data, separator.len);
                        offset += separator.len;
                    }
                    memcpy(buffer + offset, parts[i].data, parts[i].len);
                    offset += parts[i].len;
                }
                memcpy(buffer + offset, ending.data, ending.len);
                offset += ending.len;
                buffer[offset] = '\0';
                if (output.kind == TY_VALUE_NONE) {
                    if (offset > 0) fwrite(buffer, 1, offset, stdout);
                    if (flush_output) fflush(stdout);
                } else if (output.kind == TY_VALUE_FILE) {
                    TyString text = ty_string_copy(buffer, offset);
                    if (!text.data || write_file_value_text(&output.as.file, text, flush_output) != 0) rc = -1;
                    if (rc == 0 && file_expr && file_expr->kind == TY_EXPR_VAR) {
                        char file_name[256];
                        if (expr_var_name_copy(file_expr, file_name, sizeof(file_name))) {
                            if (ty_frame_set_local(frame, file_name, ty_value_clone(&output)) != 0) rc = -1;
                        }
                    }
                    ty_string_free(&text);
                }
                free(buffer);
            }
        }
        for (size_t i = 0; i < part_count; i++) ty_string_free(&parts[i]);
        free(parts);
        ty_string_free(&separator);
        ty_string_free(&ending);
        ty_value_free(&output);
        if (rc != 0) return -1;
        *out = ty_none();
        return 0;
    }
    if ((expr_var_name_is(expr->left, "__tyrion_delete_index") && expr->children.len == 2) ||
        (expr_var_name_is(expr->left, "__tyrion_delete_dict_key") && expr->children.len == 2) ||
        (expr_var_name_is(expr->left, "__tyrion_delete_slice") && expr->children.len == 3)) {
        TyValue values = ty_none();
        TyValue first = ty_none();
        TyValue stop_value = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &values) != 0 ||
            ty_eval_expr(expr->children.items[1], frame, &first) != 0 ||
            (expr_var_name_is(expr->left, "__tyrion_delete_slice") && ty_eval_expr(expr->children.items[2], frame, &stop_value) != 0)) {
            ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
            return -1;
        }
        if (expr_var_name_is(expr->left, "__tyrion_delete_dict_key") ||
            (expr_var_name_is(expr->left, "__tyrion_delete_index") && values.kind == TY_VALUE_DICT)) {
            if (values.kind != TY_VALUE_DICT || first.kind != TY_VALUE_STRING) { ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value); return -1; }
            bool found = false;
            TyValue replacement = ty_dict();
            for (size_t i = 0; i < values.as.dict->len; i++) {
                TyDictEntry *entry = &values.as.dict->items[i];
                if (entry->key.len == first.as.s->len && memcmp(entry->key.data, first.as.s->data, first.as.s->len) == 0) { found = true; continue; }
                if (ty_dict_set(&replacement, entry->key.data, ty_value_clone(entry->value)) != 0) { ty_value_free(&replacement); ty_value_free(&values); ty_value_free(&first); return -1; }
            }
            ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
            if (!found) { ty_value_free(&replacement); return -1; }
            *out = replacement; return 0;
        }
        if (values.kind != TY_VALUE_LIST ||
            (expr_var_name_is(expr->left, "__tyrion_delete_index") && first.kind != TY_VALUE_INT) ||
            (expr_var_name_is(expr->left, "__tyrion_delete_slice") && first.kind != TY_VALUE_INT && first.kind != TY_VALUE_NONE) ||
            (expr_var_name_is(expr->left, "__tyrion_delete_slice") && stop_value.kind != TY_VALUE_INT && stop_value.kind != TY_VALUE_NONE)) {
            ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
            return -1;
        }
        int64_t start = first.kind == TY_VALUE_NONE ? 0 : first.as.i;
        int64_t stop = (int64_t)values.as.list->len;
        if (expr_var_name_is(expr->left, "__tyrion_delete_index")) {
            if (start < 0) start += (int64_t)values.as.list->len;
            if (start < 0 || (size_t)start >= values.as.list->len) {
                ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                return -1;
            }
            stop = start + 1;
        } else {
            if (stop_value.kind == TY_VALUE_INT) stop = stop_value.as.i;
            if (start < 0) start += (int64_t)values.as.list->len;
            if (stop < 0) stop += (int64_t)values.as.list->len;
            if (start < 0) start = 0;
            if (stop < 0) stop = 0;
            if (start > (int64_t)values.as.list->len) start = (int64_t)values.as.list->len;
            if (stop > (int64_t)values.as.list->len) stop = (int64_t)values.as.list->len;
        }
        TyValue result = ty_list();
        for (size_t i = 0; i < values.as.list->len; i++) {
            if ((int64_t)i < start || (int64_t)i >= stop) {
                if (ty_list_append(&result, ty_value_clone(&values.as.list->items[i])) != 0) {
                    ty_value_free(&result); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                    return -1;
                }
            }
        }
        ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
        *out = result;
        return 0;
    }
    if (expr_var_name_is(expr->left, "range")) {
        size_t positional = call_positional_count(expr);
        if (positional < 1 || positional > 3 || positional != expr->children.len) {
            pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: range expects 1 to 3 arguments")));
            return -1;
        }
        TyValue values[3] = {ty_none(), ty_none(), ty_none()};
        for (size_t i = 0; i < positional; i++) {
            if (ty_eval_expr(expr->children.items[i], frame, &values[i]) != 0 || values[i].kind != TY_VALUE_INT) {
                for (size_t j = 0; j < positional; j++) ty_value_free(&values[j]);
                pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: 'range' integer arguments expected")));
                return -1;
            }
        }
        int64_t start = positional == 1 ? 0 : values[0].as.i;
        int64_t stop = positional == 1 ? values[0].as.i : values[1].as.i;
        int64_t step = positional == 3 ? values[2].as.i : 1;
        for (size_t i = 0; i < positional; i++) ty_value_free(&values[i]);
        if (step == 0) {
            pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("ValueError: range() arg 3 must not be zero")));
            return -1;
        }
        *out = range_value_new(start, stop, step);
        return out->kind == TY_VALUE_RANGE ? 0 : -1;
    }
    if (expr_var_name_is(expr->left, "len") && expr->children.len == 1) {
        TyValue arg;
        if (ty_eval_expr(expr->children.items[0], frame, &arg) != 0) return -1;
        if (arg.kind == TY_VALUE_STRING) *out = ty_int((int64_t)arg.as.s->len);
        else if (arg.kind == TY_VALUE_LIST) *out = ty_int((int64_t)arg.as.list->len);
        else if (range_value_is(&arg)) {
            int64_t length = 0;
            if (!range_value_length(&arg, &length)) {
                ty_value_free(&arg);
                pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("TypeError: object has no len()")));
                return -1;
            }
            *out = ty_int(length);
        } else *out = ty_int(0);
        ty_value_free(&arg);
        return 0;
    }
    if (expr_var_name_is(expr->left, "str") && expr->children.len == 1) {
        TyValue arg;
        if (ty_eval_expr(expr->children.items[0], frame, &arg) != 0) {
            pending_eval_failure(frame ? frame->context : NULL, "builtin-str-argument", "str", 0);
            return -1;
        }
        *out = ty_string_value(value_to_string(&arg));
        ty_value_free(&arg);
        if (!out->as.s->data) {
            pending_eval_failure(frame ? frame->context : NULL, "builtin-str-conversion", "str", 0);
            return -1;
        }
        return 0;
    }
    if (expr_var_name_is(expr->left, "int") && expr->children.len == 1) {
        TyValue arg;
        if (ty_eval_expr(expr->children.items[0], frame, &arg) != 0) return -1;
        if (arg.kind == TY_VALUE_INT) *out = ty_int(arg.as.i);
        else if (arg.kind == TY_VALUE_FLOAT) *out = ty_int((int64_t)arg.as.f);
        else if (arg.kind == TY_VALUE_BOOL) *out = ty_int(arg.as.b ? 1 : 0);
        else if (arg.kind == TY_VALUE_STRING) *out = ty_int(strtoll(arg.as.s->data ? arg.as.s->data : "0", NULL, 10));
        else *out = ty_int(0);
        ty_value_free(&arg);
        return 0;
    }
    if (expr_var_name_is(expr->left, "float") && expr->children.len == 1) {
        TyValue arg;
        if (ty_eval_expr(expr->children.items[0], frame, &arg) != 0) return -1;
        if (arg.kind == TY_VALUE_FLOAT) *out = ty_float(arg.as.f);
        else if (arg.kind == TY_VALUE_INT) *out = ty_float((double)arg.as.i);
        else if (arg.kind == TY_VALUE_BOOL) *out = ty_float(arg.as.b ? 1.0 : 0.0);
        else if (arg.kind == TY_VALUE_STRING) *out = ty_float(strtod(arg.as.s->data ? arg.as.s->data : "0", NULL));
        else *out = ty_float(0.0);
        ty_value_free(&arg);
        return 0;
    }
    if (expr_var_name_is(expr->left, "bool") && expr->children.len == 1) {
        TyValue arg = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &arg) != 0) return -1;
        *out = ty_bool(ty_value_truthy(&arg));
        ty_value_free(&arg);
        return 0;
    }
    if ((expr_var_name_is(expr->left, "sum") || expr_var_name_is(expr->left, "any") || expr_var_name_is(expr->left, "all")) &&
        (expr->children.len == 1 || expr->children.len == 2)) {
        TyValue items = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &items) != 0) return -1;
        if (items.kind != TY_VALUE_LIST) {
            ty_value_free(&items);
            return -1;
        }
        if (expr_var_name_is(expr->left, "sum")) {
            int64_t total = 0;
            if (expr->children.len == 2) {
                TyValue initial = ty_none();
                if (ty_eval_expr(expr->children.items[1], frame, &initial) != 0 || initial.kind != TY_VALUE_INT) {
                    ty_value_free(&initial);
                    ty_value_free(&items);
                    return -1;
                }
                total = initial.as.i;
                ty_value_free(&initial);
            }
            for (size_t i = 0; i < items.as.list->len; i++) {
                if (items.as.list->items[i].kind != TY_VALUE_INT) {
                    ty_value_free(&items);
                    return -1;
                }
                total += items.as.list->items[i].as.i;
            }
            *out = ty_int(total);
        } else if (expr_var_name_is(expr->left, "any")) {
            bool result = false;
            for (size_t i = 0; i < items.as.list->len; i++) result = result || ty_value_truthy(&items.as.list->items[i]);
            *out = ty_bool(result);
        } else {
            bool result = true;
            for (size_t i = 0; i < items.as.list->len; i++) result = result && ty_value_truthy(&items.as.list->items[i]);
            *out = ty_bool(result);
        }
        ty_value_free(&items);
        return 0;
    }
    if ((expr_var_name_is(expr->left, "min") || expr_var_name_is(expr->left, "max")) && expr->children.len >= 1) {
        TyValue first = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &first) != 0) return -1;
        int64_t best = 0;
        if (first.kind == TY_VALUE_LIST) {
            if (first.as.list->len == 0 || first.as.list->items[0].kind != TY_VALUE_INT) {
                ty_value_free(&first);
                return -1;
            }
            best = first.as.list->items[0].as.i;
            for (size_t i = 1; i < first.as.list->len; i++) {
                if (first.as.list->items[i].kind != TY_VALUE_INT) {
                    ty_value_free(&first);
                    return -1;
                }
                int64_t v = first.as.list->items[i].as.i;
                if (expr_var_name_is(expr->left, "min") ? v < best : v > best) best = v;
            }
        } else if (first.kind == TY_VALUE_INT) {
            best = first.as.i;
            for (size_t i = 1; i < expr->children.len; i++) {
                TyValue v = ty_none();
                if (ty_eval_expr(expr->children.items[i], frame, &v) != 0 || v.kind != TY_VALUE_INT) {
                    ty_value_free(&v);
                    ty_value_free(&first);
                    return -1;
                }
                if (expr_var_name_is(expr->left, "min") ? v.as.i < best : v.as.i > best) best = v.as.i;
                ty_value_free(&v);
            }
        } else {
            ty_value_free(&first);
            return -1;
        }
        ty_value_free(&first);
        *out = ty_int(best);
        return 0;
    }
    if (expr_var_name_is(expr->left, "zip") && call_positional_count(expr) >= 1) {
        bool strict = false;
        const TyExpr *strict_expr = call_kwarg_child(expr, "strict");
        if (strict_expr) {
            TyValue strict_value = ty_none();
            if (ty_eval_expr(strict_expr, frame, &strict_value) != 0) {
                ty_value_free(&strict_value);
                return -1;
            }
            strict = ty_value_truthy(&strict_value);
            ty_value_free(&strict_value);
        }
        size_t positional_count = call_positional_count(expr);
        TyValue *inputs = calloc(positional_count, sizeof(*inputs));
        if (!inputs) return -1;
        for (size_t input_idx = 0; input_idx < positional_count; input_idx++) {
            inputs[input_idx] = ty_none();
            const TyExpr *input_expr = call_positional_child(expr, input_idx);
            if (!input_expr || ty_eval_expr(input_expr, frame, &inputs[input_idx]) != 0 || inputs[input_idx].kind != TY_VALUE_LIST) {
                for (size_t free_idx = 0; free_idx <= input_idx; free_idx++) ty_value_free(&inputs[free_idx]);
                free(inputs);
                return -1;
            }
        }
        if (strict) {
            size_t expected = inputs[0].as.list->len;
            for (size_t input_idx = 1; input_idx < positional_count; input_idx++) {
                if (inputs[input_idx].as.list->len != expected) {
                    for (size_t free_idx = 0; free_idx < positional_count; free_idx++) ty_value_free(&inputs[free_idx]);
                    free(inputs);
                    pending_eval_failure(frame ? frame->context : NULL, "zip-strict-length-mismatch", "zip", 0);
                    return -1;
                }
            }
        }
        TyValue result = ty_list();
        size_t n = inputs[0].as.list->len;
        for (size_t input_idx = 1; input_idx < positional_count; input_idx++)
            if (inputs[input_idx].as.list->len < n) n = inputs[input_idx].as.list->len;
        for (size_t i = 0; i < n; i++) {
            TyValue pair = ty_list();
            for (size_t input_idx = 0; input_idx < positional_count; input_idx++) {
                if (ty_list_append(&pair, ty_value_clone(&inputs[input_idx].as.list->items[i])) != 0) {
                    ty_value_free(&pair);
                    ty_value_free(&result);
                    for (size_t free_idx = 0; free_idx < positional_count; free_idx++) ty_value_free(&inputs[free_idx]);
                    free(inputs);
                    return -1;
                }
            }
            if (ty_list_append(&result, pair) != 0) {
                ty_value_free(&pair);
                ty_value_free(&result);
                for (size_t free_idx = 0; free_idx < positional_count; free_idx++) ty_value_free(&inputs[free_idx]);
                free(inputs);
                return -1;
            }
        }
        for (size_t free_idx = 0; free_idx < positional_count; free_idx++) ty_value_free(&inputs[free_idx]);
        free(inputs);
        *out = result;
        return 0;
    }
    if (expr_var_name_is(expr->left, "sorted") && (call_positional_count(expr) == 1 || call_positional_count(expr) == 2)) {
        const TyExpr *items_expr = call_positional_child(expr, 0);
        const TyExpr *key_expr = call_kwarg_child(expr, "key");
        if (!key_expr) key_expr = call_positional_child(expr, 1);
        TyValue items = ty_none();
        if (!items_expr || ty_eval_expr(items_expr, frame, &items) != 0) return -1;
        if (items.kind != TY_VALUE_LIST) {
            ty_value_free(&items);
            return -1;
        }
        TyValue result = ty_value_clone(&items);
        for (size_t i = 0; i < result.as.list->len; i++) {
            for (size_t j = i + 1; j < result.as.list->len; j++) {
                TyValue key_i = ty_none();
                TyValue key_j = ty_none();
                int cmp = 0;
                int rc = 0;
                if (key_expr && key_expr->kind == TY_EXPR_LAMBDA) {
                    rc = eval_lambda_key(key_expr, frame, &result.as.list->items[i], &key_i);
                    if (rc == 0) rc = eval_lambda_key(key_expr, frame, &result.as.list->items[j], &key_j);
                } else {
                    key_i = ty_value_clone(&result.as.list->items[i]);
                    key_j = ty_value_clone(&result.as.list->items[j]);
                }
                if (rc != 0 || compare_values(&key_i, &key_j, &cmp) != 0) {
                    ty_value_free(&key_i);
                    ty_value_free(&key_j);
                    ty_value_free(&items);
                    ty_value_free(&result);
                    return -1;
                }
                ty_value_free(&key_i);
                ty_value_free(&key_j);
                if (cmp > 0) {
                    TyValue tmp = result.as.list->items[i];
                    result.as.list->items[i] = result.as.list->items[j];
                    result.as.list->items[j] = tmp;
                }
            }
        }
        ty_value_free(&items);
        *out = result;
        return 0;
    }
    if (expr_var_name_is(expr->left, "enumerate") && (call_positional_count(expr) == 1 || call_positional_count(expr) == 2)) {
        TyValue iterable = ty_none();
        const TyExpr *iterable_expr = call_positional_child(expr, 0);
        if (!iterable_expr || ty_eval_expr(iterable_expr, frame, &iterable) != 0) return -1;
        int64_t start = 0;
        const TyExpr *start_expr = call_kwarg_child(expr, "start");
        if (!start_expr) start_expr = call_positional_child(expr, 1);
        if (start_expr) {
            TyValue start_value = ty_none();
            if (ty_eval_expr(start_expr, frame, &start_value) != 0 || start_value.kind != TY_VALUE_INT) {
                ty_value_free(&start_value);
                ty_value_free(&iterable);
                return -1;
            }
            start = start_value.as.i;
            ty_value_free(&start_value);
        }
        TyValue result = ty_list();
        if (iterable.kind == TY_VALUE_LIST) {
            for (size_t i = 0; i < iterable.as.list->len; i++) {
                TyValue pair = ty_list();
                if (ty_list_append(&pair, ty_int(start + (int64_t)i)) != 0 ||
                    ty_list_append(&pair, ty_value_clone(&iterable.as.list->items[i])) != 0 ||
                    ty_list_append(&result, pair) != 0) {
                    ty_value_free(&pair);
                    ty_value_free(&result);
                    ty_value_free(&iterable);
                    return -1;
                }
            }
        } else if (iterable.kind == TY_VALUE_STRING) {
            for (size_t i = 0; i < iterable.as.s->len; i++) {
                TyValue pair = ty_list();
                if (ty_list_append(&pair, ty_int(start + (int64_t)i)) != 0 ||
                    ty_list_append(&pair, ty_string_value(ty_string_copy(iterable.as.s->data + i, 1))) != 0 ||
                    ty_list_append(&result, pair) != 0) {
                    ty_value_free(&pair);
                    ty_value_free(&result);
                    ty_value_free(&iterable);
                    return -1;
                }
            }
        } else {
            ty_value_free(&iterable);
            ty_value_free(&result);
            return -1;
        }
        ty_value_free(&iterable);
        *out = result;
        return 0;
    }
    if (expr_var_name_is(expr->left, "open") && (call_positional_count(expr) == 1 || call_positional_count(expr) == 2)) {
        TyValue path = ty_none();
        TyValue mode = ty_string_value(ty_string_from_cstr("r"));
        const TyExpr *path_expr = call_positional_child(expr, 0);
        const TyExpr *mode_expr = call_positional_child(expr, 1);
        if (!path_expr || ty_eval_expr(path_expr, frame, &path) != 0) return -1;
        if (mode_expr) {
            ty_value_free(&mode);
            if (ty_eval_expr(mode_expr, frame, &mode) != 0) {
                ty_value_free(&path);
                return -1;
            }
        }
        TyString path_text = value_to_string(&path);
        TyString mode_text = value_to_string(&mode);
        ty_value_free(&path);
        ty_value_free(&mode);
        if (!path_text.data || !mode_text.data) {
            ty_string_free(&path_text);
            ty_string_free(&mode_text);
            return -1;
        }
        *out = ty_file_value(path_text, mode_text);
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_getenv") && expr->children.len == 1) {
        TyValue name = ty_none();
        if (ty_eval_expr(expr->children.items[0], frame, &name) != 0) return -1;
        TyString name_text = value_to_string(&name);
        ty_value_free(&name);
        if (!name_text.data) return -1;
        const char *value = getenv(name_text.data);
        ty_string_free(&name_text);
        *out = ty_string_value(ty_string_from_cstr(value ? value : ""));
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_native_wall_time") && expr->children.len == 0) {
        *out = ty_int((int64_t)time(NULL));
        return 0;
    }
    if (expr_var_name_is(expr->left, "time") && expr->children.len == 0) {
        *out = ty_int((int64_t)time(NULL));
        return 0;
    }
    if (expr_var_name_is(expr->left, "__tyrion_current_exe") && expr->children.len == 0) {
        *out = ty_string_value(ty_string_from_cstr("tyrionc"));
        return 0;
    }
    if (expr_var_name_is(expr->left, "method_append") && expr->children.len == 2) {
        TyValue list;
        TyValue item;
        if (ty_eval_expr(expr->children.items[0], frame, &list) != 0) return -1;
        if (ty_eval_expr(expr->children.items[1], frame, &item) != 0) {
            ty_value_free(&list);
            return -1;
        }
        if (list.kind != TY_VALUE_LIST || ty_list_append(&list, item) != 0) {
            ty_value_free(&item);
            ty_value_free(&list);
            return -1;
        }
        *out = list;
        return 0;
    }
    char call_name[256];
    if (expr_var_name_copy(expr->left, call_name, sizeof(call_name)) && context && context->tokens && context->program && context->statements &&
        ty_program_find_class(context->program, call_name)) {
        TyValue object = ty_object_value(ty_string_from_cstr(call_name));
        if (object.kind != TY_VALUE_OBJECT) return -1;
        char init_name[512];
        snprintf(init_name, sizeof(init_name), "%s.__init__", call_name);
        if (ty_program_find_function(context->program, init_name)) {
            size_t argc = expr->children.len + 1u;
            TyValue *args = (TyValue *)calloc(argc, sizeof(TyValue));
            bool *supplied = (bool *)calloc(argc, sizeof(bool));
            bool *owned = (bool *)calloc(argc, sizeof(bool));
            if (!args || !supplied || !owned) {
                free(args);
                free(supplied);
                free(owned);
                ty_value_free(&object);
                return -1;
            }
            args[0] = object;
            supplied[0] = true;
            for (size_t i = 0; i < expr->children.len; i++) {
                args[i + 1] = ty_none();
                if (eval_call_argument(expr->children.items[i], frame, &args[i + 1], &owned[i + 1]) != 0) {
                    free_call_arguments(args, owned, i + 2);
                    free(args);
                    free(supplied);
                    free(owned);
                    ty_value_free(&object);
                    return -1;
                }
                supplied[i + 1] = true;
            }
            TyValue ignored = ty_none();
            int rc = execute_function_with_bound_args(context, init_name, args, supplied, argc, &ignored);
            ty_value_free(&ignored);
            free_call_arguments(args, owned, argc);
            free(args);
            free(supplied);
            free(owned);
            if (rc != 0) {
                ty_value_free(&object);
                return -1;
            }
        }
        *out = object;
        return 0;
    }
    if (expr_var_name_copy(expr->left, call_name, sizeof(call_name))) {
        const TyValue *callee = ty_frame_lookup_const(frame, call_name);
        if (callee && callee->kind == TY_VALUE_LAMBDA && expr->children.len == 1) {
            TyValue arg = ty_none();
            if (ty_eval_expr(expr->children.items[0], frame, &arg) != 0) return -1;
            int rc = invoke_lambda_value(callee, frame, &arg, 1, out);
            ty_value_free(&arg);
            return rc;
        }
    }
    if (expr_var_name_copy(expr->left, call_name, sizeof(call_name)) && context && context->tokens && context->program && context->statements &&
        ty_program_find_function(context->program, call_name)) {
        const TyFunction *fn = ty_program_find_function(context->program, call_name);
        TyValue *expanded = NULL;
        bool *expanded_owned = NULL;
        size_t expanded_len = 0;
        size_t expanded_cap = 0;
        for (size_t i = 0; i < expr->children.len; i++) {
            const TyExpr *child = expr->children.items[i];
            if (expr_kind_is_kwarg(child)) continue;
            TyValue value = ty_none();
            bool owned_value = false;
            const TyExpr *value_expr = child;
            if (child->kind == TY_EXPR_STARRED) value_expr = child->left;
            if (eval_call_argument(value_expr, frame, &value, &owned_value) != 0) {
                free_call_arguments(expanded, expanded_owned, expanded_len);
                free(expanded);
                free(expanded_owned);
                pending_eval_failure(frame ? frame->context : NULL, "call-argument-evaluation", call_name, i);
                return -1;
            }
            if (child->kind == TY_EXPR_STARRED) {
                if (value.kind != TY_VALUE_LIST) {
                    if (owned_value) ty_value_free(&value);
                    free_call_arguments(expanded, expanded_owned, expanded_len);
                    free(expanded);
                    free(expanded_owned);
                    pending_eval_failure(frame ? frame->context : NULL, "starred-argument-not-iterable", call_name, i);
                    return -1;
                }
                for (size_t j = 0; j < value.as.list->len; j++) {
                    if (expanded_len == expanded_cap) {
                        size_t next = expanded_cap == 0 ? 8 : expanded_cap * 2;
                        if (grow_call_arguments(&expanded, &expanded_owned, expanded_cap, next) != 0) {
                            ty_value_free(&value);
                            free_call_arguments(expanded, expanded_owned, expanded_len);
                            free(expanded);
                            free(expanded_owned);
                            pending_eval_failure(frame ? frame->context : NULL, "starred-argument-allocation", call_name, i);
                            return -1;
                        }
                        expanded_cap = next;
                    }
                    expanded[expanded_len] = ty_value_clone(&value.as.list->items[j]);
                    expanded_owned[expanded_len] = true;
                    expanded_len++;
                }
                if (owned_value) ty_value_free(&value);
            } else {
                if (expanded_len == expanded_cap) {
                    size_t next = expanded_cap == 0 ? 8 : expanded_cap * 2;
                    if (grow_call_arguments(&expanded, &expanded_owned, expanded_cap, next) != 0) {
                        if (owned_value) ty_value_free(&value);
                        free_call_arguments(expanded, expanded_owned, expanded_len);
                        free(expanded);
                        free(expanded_owned);
                        pending_eval_failure(frame ? frame->context : NULL, "call-argument-allocation", call_name, i);
                        return -1;
                    }
                    expanded_cap = next;
                }
                expanded[expanded_len] = value;
                expanded_owned[expanded_len] = owned_value;
                expanded_len++;
            }
        }
        size_t argc = fn->param_count > expanded_len ? fn->param_count : expanded_len;
        TyValue *args = argc > 0 ? (TyValue *)calloc(argc, sizeof(TyValue)) : NULL;
        bool *supplied = argc > 0 ? (bool *)calloc(argc, sizeof(bool)) : NULL;
        bool *owned = argc > 0 ? (bool *)calloc(argc, sizeof(bool)) : NULL;
        if ((argc > 0 && (!args || !supplied || !owned))) {
            free(args);
            free(supplied);
            free(owned);
            pending_eval_failure(frame ? frame->context : NULL, "call-argument-allocation", call_name, argc);
            return -1;
        }
        for (size_t i = 0; i < argc; i++) args[i] = ty_none();
        for (size_t i = 0; i < expanded_len; i++) {
            args[i] = expanded[i];
            owned[i] = expanded_owned[i];
            supplied[i] = true;
            expanded[i] = ty_none();
        }
        free(expanded);
        free(expanded_owned);
        size_t positional = expanded_len;
        for (size_t i = 0; i < expr->children.len; i++) {
            const TyExpr *child = expr->children.items[i];
            if (!expr_kind_is_kwarg(child)) continue;
            size_t target = positional;
            const TyExpr *value_expr = child;
            if (expr_kind_is_kwarg(child)) {
                target = fn->param_count;
                for (size_t p = 0; p < fn->param_count; p++) {
                    if (fn->params[p].name.len == child->text.len &&
                        memcmp(fn->params[p].name.data, child->text.data, child->text.len) == 0) {
                        target = p;
                        break;
                    }
                }
                value_expr = child->left;
            }
            if (target >= argc) {
                free_call_arguments(args, owned, argc);
                free(args);
                free(supplied);
                free(owned);
                pending_eval_failure(frame ? frame->context : NULL, "call-argument-target", call_name, target);
                return -1;
            }
            if (owned[target]) ty_value_free(&args[target]);
            owned[target] = false;
            if (eval_call_argument(value_expr, frame, &args[target], &owned[target]) != 0) {
                free_call_arguments(args, owned, argc);
                free(args);
                free(supplied);
                free(owned);
                pending_eval_failure(frame ? frame->context : NULL, "call-argument-evaluation", call_name, target);
                return -1;
            }
            supplied[target] = true;
        }
        int rc = execute_function_with_bound_args(context, call_name, args, supplied, argc, out);
        free_call_arguments(args, owned, argc);
        free(args);
        free(supplied);
        free(owned);
        if (rc != 0) pending_eval_failure(frame ? frame->context : NULL, "call-body", call_name, argc);
        return rc;
    }
    return -1;
}

int ty_eval_expr(const TyExpr *expr, TyFrame *frame, TyValue *out) {
    if (!expr || !out) return -1;
    TyEvalContext *context = frame ? frame->context : NULL;
    switch (expr->kind) {
        case TY_EXPR_NONE: *out = ty_none(); return 0;
        case TY_EXPR_BOOL: *out = ty_bool(expr->bool_value); return 0;
        case TY_EXPR_INT: *out = ty_int(expr->int_value); return 0;
        case TY_EXPR_FLOAT: *out = ty_float(expr->float_value); return 0;
        case TY_EXPR_STRING: *out = ty_string_value(ty_string_copy(expr->text.data, expr->text.len)); return 0;
        case TY_EXPR_KWARG: return ty_eval_expr(expr->left, frame, out);
        case TY_EXPR_LAMBDA:
            *out = ty_none();
            out->kind = TY_VALUE_LAMBDA;
            out->as.lambda.param = ty_string_copy(expr->text.data, expr->text.len);
            out->as.lambda.body = ty_expr_clone(expr->left);
            if (!out->as.lambda.param.data || (expr->left && !out->as.lambda.body)) {
                ty_value_free(out);
                return -1;
            }
            return 0;
        case TY_EXPR_VAR: {
            const TyValue *value = ty_frame_lookup_const(frame, expr->text.data);
            if (!value && expr->text.len == 8 && memcmp(expr->text.data, "SEEK_SET", 8) == 0) {
                *out = ty_int(0);
                return 0;
            }
            if (!value && expr->text.len == 8 && memcmp(expr->text.data, "SEEK_CUR", 8) == 0) {
                *out = ty_int(1);
                return 0;
            }
            if (!value && expr->text.len == 8 && memcmp(expr->text.data, "SEEK_END", 8) == 0) {
                *out = ty_int(2);
                return 0;
            }
            if (!value && expr->text.len == 4 && memcmp(expr->text.data, "None", 4) == 0) {
                *out = ty_none();
                return 0;
            }
            if (!value) {
                if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                    fprintf(stderr, "missing-variable function=%s name=%.*s\n",
                            frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>",
                            (int)expr->text.len, expr->text.data ? expr->text.data : "");
                }
                return -1;
            }
            *out = ty_value_retain(value);
            if (value->kind != TY_VALUE_NONE && out->kind == TY_VALUE_NONE) {
                if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                    fprintf(stderr, "variable-retain-failed function=%s name=%.*s type=%s\n",
                            frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>",
                            (int)expr->text.len, expr->text.data ? expr->text.data : "", ty_value_type_name(value));
                }
                return -1;
            }
            return 0;
        }
        case TY_EXPR_UNARY: {
            TyValue value;
            if (ty_eval_expr(expr->left, frame, &value) != 0) return -1;
            if (expr->op == TY_TOKEN_MINUS && value.kind == TY_VALUE_INT) *out = ty_int(-value.as.i);
            else if (expr->op == TY_TOKEN_MINUS && value.kind == TY_VALUE_FLOAT) *out = ty_float(-value.as.f);
            else if (expr->op == TY_TOKEN_TILDE && value.kind == TY_VALUE_INT) *out = ty_int(~value.as.i);
            else if (expr->op == TY_TOKEN_KW_NOT) *out = ty_bool(!ty_value_truthy(&value));
            else {
                ty_value_free(&value);
                return -1;
            }
            ty_value_free(&value);
            return 0;
        }
        case TY_EXPR_BINARY: {
            TyValue left;
            TyValue right;
            if (ty_eval_expr(expr->left, frame, &left) != 0) {
                pending_eval_failure(frame ? frame->context : NULL, "binary-left", ty_token_kind_name(expr->op), 0);
                return -1;
            }
            /* Logical operators must decide whether the right expression is
               reachable before evaluating it. Besides matching language
               semantics, this is essential for guarded indexing patterns in
               the compiler (for example, i < len(items) and items[i] ...). */
            if (expr->op == TY_TOKEN_KW_AND && !ty_value_truthy(&left)) {
                ty_value_free(&left);
                *out = ty_bool(false);
                return 0;
            }
            if (expr->op == TY_TOKEN_KW_OR && ty_value_truthy(&left)) {
                ty_value_free(&left);
                *out = ty_bool(true);
                return 0;
            }
            if (ty_eval_expr(expr->right, frame, &right) != 0) {
                ty_value_free(&left);
                pending_eval_failure(frame ? frame->context : NULL, "binary-right", ty_token_kind_name(expr->op), 1);
                return -1;
            }
            int rc = eval_binary(frame ? frame->context : NULL, expr->op, left, right, out);
            if (rc != 0) pending_eval_failure(frame ? frame->context : NULL, "binary-operation", ty_token_kind_name(expr->op), 0);
            return rc;
        }
        case TY_EXPR_LIST:
        case TY_EXPR_TUPLE:
        case TY_EXPR_SET: {
            TyValue list = ty_list();
            for (size_t i = 0; i < expr->children.len; i++) {
                TyValue item = ty_none();
                if (ty_eval_expr(expr->children.items[i], frame, &item) != 0) {
                    ty_value_free(&list);
                    return -1;
                }
                if (ty_list_append(&list, item) != 0) {
                    ty_value_free(&item);
                    ty_value_free(&list);
                    return -1;
                }
            }
            *out = list;
            return 0;
        }
        case TY_EXPR_DICT: {
            TyValue dict = ty_dict();
            for (size_t i = 0; i + 1 < expr->children.len; i += 2) {
                TyValue key = ty_none();
                TyValue value = ty_none();
                int key_rc = ty_eval_expr(expr->children.items[i], frame, &key);
                int value_rc = key_rc == 0 ? ty_eval_expr(expr->children.items[i + 1], frame, &value) : -1;
                if (key_rc != 0 || value_rc != 0) {
                    if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                        fprintf(stderr, "dict-entry-evaluation-failed function=%s entry=%zu key-rc=%d value-rc=%d\n",
                                frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>",
                                i / 2, key_rc, value_rc);
                    }
                    ty_value_free(&key);
                    ty_value_free(&value);
                    ty_value_free(&dict);
                    return -1;
                }
                TyString key_text = value_to_string(&key);
                ty_value_free(&key);
                if (!key_text.data) {
                    ty_string_free(&key_text);
                    ty_value_free(&value);
                    ty_value_free(&dict);
                    return -1;
                }
                if (ty_dict_set(&dict, key_text.data, value) != 0) {
                    if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                        fprintf(stderr, "dict-entry-publication-failed function=%s entry=%zu key=%s value-type=%s\n",
                                frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>",
                                i / 2, key_text.data, ty_value_type_name(&value));
                    }
                    ty_string_free(&key_text);
                    ty_value_free(&dict);
                    return -1;
                }
                ty_string_free(&key_text);
            }
            *out = dict;
            return 0;
        }
        case TY_EXPR_LIST_COMP: {
            TyValue iterable = ty_none();
            if (ty_eval_expr(expr->right, frame, &iterable) != 0 || iterable.kind != TY_VALUE_LIST) {
                ty_value_free(&iterable);
                return -1;
            }
            char var[256];
            if (expr->text.len + 1 > sizeof(var)) {
                ty_value_free(&iterable);
                return -1;
            }
            memcpy(var, expr->text.data, expr->text.len);
            var[expr->text.len] = '\0';
            TyValue result = ty_list();
            for (size_t i = 0; i < iterable.as.list->len; i++) {
                if (frame_set_iteration_value(frame, var, &iterable.as.list->items[i]) != 0) {
                    ty_value_free(&iterable);
                    ty_value_free(&result);
                    return -1;
                }
                bool include = true;
                if (expr->children.len > 0) {
                    TyValue cond = ty_none();
                    if (ty_eval_expr(expr->children.items[0], frame, &cond) != 0) {
                        ty_value_free(&iterable);
                        ty_value_free(&result);
                        return -1;
                    }
                    include = ty_value_truthy(&cond);
                    ty_value_free(&cond);
                }
                if (include) {
                    TyValue item = ty_none();
                    if (ty_eval_expr(expr->left, frame, &item) != 0 || ty_list_append(&result, item) != 0) {
                        ty_value_free(&item);
                        ty_value_free(&iterable);
                        ty_value_free(&result);
                        return -1;
                    }
                }
            }
            ty_value_free(&iterable);
            *out = result;
            return 0;
        }
        case TY_EXPR_DICT_COMP: {
            if (expr->children.len == 0) return -1;
            TyValue iterable = ty_none();
            if (ty_eval_expr(expr->children.items[0], frame, &iterable) != 0 || iterable.kind != TY_VALUE_LIST) {
                ty_value_free(&iterable);
                return -1;
            }
            char var[256];
            if (expr->text.len + 1 > sizeof(var)) {
                ty_value_free(&iterable);
                return -1;
            }
            memcpy(var, expr->text.data, expr->text.len);
            var[expr->text.len] = '\0';
            TyValue result = ty_dict();
            for (size_t i = 0; i < iterable.as.list->len; i++) {
                if (frame_set_iteration_value(frame, var, &iterable.as.list->items[i]) != 0) {
                    ty_value_free(&iterable);
                    ty_value_free(&result);
                    return -1;
                }
                bool include = true;
                if (expr->children.len > 1) {
                    TyValue cond = ty_none();
                    if (ty_eval_expr(expr->children.items[1], frame, &cond) != 0) {
                        ty_value_free(&iterable);
                        ty_value_free(&result);
                        return -1;
                    }
                    include = ty_value_truthy(&cond);
                    ty_value_free(&cond);
                }
                if (include) {
                    TyValue key = ty_none();
                    TyValue value = ty_none();
                    if (ty_eval_expr(expr->left, frame, &key) != 0 || ty_eval_expr(expr->right, frame, &value) != 0) {
                        ty_value_free(&key);
                        ty_value_free(&value);
                        ty_value_free(&iterable);
                        ty_value_free(&result);
                        return -1;
                    }
                    TyString key_text = value_to_string(&key);
                    ty_value_free(&key);
                    if (!key_text.data || ty_dict_set(&result, key_text.data, value) != 0) {
                        ty_string_free(&key_text);
                        ty_value_free(&iterable);
                        ty_value_free(&result);
                        return -1;
                    }
                    ty_string_free(&key_text);
                }
            }
            ty_value_free(&iterable);
            *out = result;
            return 0;
        }
        case TY_EXPR_INDEX: {
            TyValue base;
            TyValue idx;
            if (ty_eval_expr(expr->left, frame, &base) != 0) return -1;
            if (ty_eval_expr(expr->right, frame, &idx) != 0) {
                ty_value_free(&base);
                return -1;
            }
            if ((base.kind == TY_VALUE_LIST || base.kind == TY_VALUE_STRING) && idx.kind != TY_VALUE_INT) {
                if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                    fprintf(stderr, "index-invalid-index-type function=%s base-type=%s index-type=%s\n",
                            frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>",
                            ty_value_type_name(&base), ty_value_type_name(&idx));
                }
                ty_value_free(&base);
                ty_value_free(&idx);
                return -1;
            }
            int64_t i = idx.kind == TY_VALUE_INT ? idx.as.i : 0;
            if (base.kind == TY_VALUE_LIST && i >= 0 && (size_t)i < base.as.list->len) value_read_from_owner(&base.as.list->items[i], out);
            else if (base.kind == TY_VALUE_LIST && (i = normalize_index(i, base.as.list->len)) >= 0 && (size_t)i < base.as.list->len) value_read_from_owner(&base.as.list->items[i], out);
            else if (base.kind == TY_VALUE_LIST) {
                if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                    fprintf(stderr, "index-out-of-range function=%s index=%lld length=%zu\n", frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>", (long long)i, base.as.list->len);
                }
                *out = ty_none();
            }
            else if (base.kind == TY_VALUE_STRING && (i = normalize_index(i, base.as.s->len)) >= 0 && (size_t)i < base.as.s->len) *out = ty_string_value(ty_string_copy(base.as.s->data + i, 1));
            else if (range_value_is(&base) && idx.kind == TY_VALUE_INT) {
                if (!range_value_at(&base, idx.as.i, out)) *out = ty_none();
            }
            else if (base.kind == TY_VALUE_DICT || base.kind == TY_VALUE_AST_RECORD) {
                TyString key = value_to_string(&idx);
                const TyValue *value = ty_dict_get_const(&base, key.data ? key.data : "");
                if (value) value_read_from_owner(value, out);
                else {
                    if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                        fprintf(stderr, "missing-key function=%s key=%s keys=", frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>", key.data ? key.data : "");
                        for (size_t entry_idx = 0; entry_idx < base.as.dict->len; entry_idx++) {
                            if (entry_idx != 0) fputc(',', stderr);
                            fwrite(base.as.dict->items[entry_idx].key.data, 1, base.as.dict->items[entry_idx].key.len, stderr);
                        }
                        fputc('\n', stderr);
                    }
                    *out = ty_none();
                }
                ty_string_free(&key);
            }
            else if (base.kind == TY_VALUE_TOKEN_RECORD) {
                TyString key = value_to_string(&idx);
                if (key.data && strcmp(key.data, "kind") == 0) *out = ty_string_value(ty_string_copy(base.as.token.kind.data, base.as.token.kind.len));
                else if (key.data && strcmp(key.data, "text") == 0) *out = ty_string_value(ty_string_copy(base.as.token.text.data, base.as.token.text.len));
                else if (key.data && strcmp(key.data, "line") == 0) *out = ty_int(base.as.token.line);
                else if (key.data && strcmp(key.data, "column") == 0) *out = ty_int(base.as.token.column);
                else *out = ty_none();
                ty_string_free(&key);
            }
            else {
                if (getenv("TYRION_EVAL_TRACE_MISSING_KEYS")) {
                    fprintf(stderr, "index-invalid-base function=%s type=%s\n",
                            frame && frame->context && frame->context->function_name ? frame->context->function_name : "<unknown>",
                            ty_value_type_name(&base));
                }
                *out = ty_none();
            }
            ty_value_free(&base);
            ty_value_free(&idx);
            return 0;
        }
        case TY_EXPR_SLICE: {
            TyValue base = ty_none();
            if (ty_eval_expr(expr->left, frame, &base) != 0) return -1;
            int64_t start = 0;
            int64_t end = 0;
            bool has_start = expr->right != NULL;
            bool has_end = expr->children.len > 0;
            size_t len = base.kind == TY_VALUE_LIST ? base.as.list->len : (base.kind == TY_VALUE_STRING ? base.as.s->len : 0);
            end = (int64_t)len;
            if (has_start) {
                TyValue start_value = ty_none();
                if (ty_eval_expr(expr->right, frame, &start_value) != 0 || start_value.kind != TY_VALUE_INT) {
                    ty_value_free(&start_value);
                    ty_value_free(&base);
                    return -1;
                }
                start = normalize_index(start_value.as.i, len);
                ty_value_free(&start_value);
            }
            if (has_end) {
                TyValue end_value = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &end_value) != 0 || end_value.kind != TY_VALUE_INT) {
                    ty_value_free(&end_value);
                    ty_value_free(&base);
                    return -1;
                }
                end = normalize_index(end_value.as.i, len);
                ty_value_free(&end_value);
            }
            if (start < 0) start = 0;
            if (end < start) end = start;
            if (end > (int64_t)len) end = (int64_t)len;
            if (base.kind == TY_VALUE_STRING) {
                *out = ty_string_value(ty_string_copy(base.as.s->data + start, (size_t)(end - start)));
            } else if (base.kind == TY_VALUE_LIST) {
                TyValue list = ty_list();
                for (int64_t i = start; i < end; i++) {
                    if (append_sequence_item(&list, ty_value_clone(&base.as.list->items[i])) != 0) {
                        ty_value_free(&list);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                *out = list;
            } else {
                ty_value_free(&base);
                return -1;
            }
            ty_value_free(&base);
            return 0;
        }
        case TY_EXPR_CALL: return eval_call(expr, frame, out);
        case TY_EXPR_ATTR: {
            TyValue base = ty_none();
            if (ty_eval_expr(expr->left, frame, &base) != 0) return -1;
            if (range_value_is(&base)) {
                int64_t field = 0;
                if (range_value_field(&base, expr->text.data ? expr->text.data : "", &field)) *out = ty_int(field);
                else *out = ty_none();
                ty_value_free(&base);
                return 0;
            }
            if (base.kind == TY_VALUE_OBJECT) {
                const TyValue *attr = ty_object_attr_get_const(&base, expr->text.data ? expr->text.data : "");
                *out = attr ? ty_value_clone(attr) : ty_none();
                ty_value_free(&base);
                return 0;
            }
            ty_value_free(&base);
            return -1;
        }
        case TY_EXPR_METHOD_CALL: {
            /*
             * A method on an indexed aggregate is an lvalue operation, not a
             * request to clone the complete aggregate before mutation. This
             * keeps nested builders linear while preserving the historical
             * value-returning behavior for methods on plain variables.
             */
            if (expr->left && expr->left->kind == TY_EXPR_INDEX &&
                (method_name_is(expr, "append") || method_name_is(expr, "add") ||
                 method_name_is(expr, "remove")) &&
                expr->children.len == 1) {
                TyValue *container = NULL;
                const TyExpr *index_expr = expr->left;
                if (index_expr->left && index_expr->left->kind == TY_EXPR_VAR) {
                    TyValue *owner = ty_frame_lookup(frame, index_expr->left->text.data);
                    TyValue key = ty_none();
                    if (!owner || ty_eval_expr(index_expr->right, frame, &key) != 0) {
                        ty_value_free(&key);
                        return -1;
                    }
                    if (owner->kind == TY_VALUE_DICT || owner->kind == TY_VALUE_AST_RECORD) {
                        TyString key_text = value_to_string(&key);
                        if (key_text.data) container = ty_dict_get(owner, key_text.data);
                        ty_string_free(&key_text);
                    } else if (owner->kind == TY_VALUE_LIST && key.kind == TY_VALUE_INT) {
                        int64_t index = normalize_index(key.as.i, owner->as.list->len);
                        if (index >= 0 && (size_t)index < owner->as.list->len) {
                            container = &owner->as.list->items[index];
                        }
                    }
                    ty_value_free(&key);
                }
                if (container && container->kind == TY_VALUE_LIST) {
                    TyValue item = ty_none();
                    if (ty_eval_expr(expr->children.items[0], frame, &item) != 0) return -1;
                    if (method_name_is(expr, "remove")) {
                        for (size_t i = 0; i < container->as.list->len; i++) {
                            if (value_equal_shallow(&container->as.list->items[i], &item)) {
                                if (ty_list_remove_at(container, i, NULL) != 0) {
                                    ty_value_free(&item);
                                    return -1;
                                }
                                break;
                            }
                        }
                        ty_value_free(&item);
                    } else if (ty_list_append(container, item) != 0) {
                        ty_value_free(&item);
                        return -1;
                    }
                    *out = ty_value_retain(container);
                    return 0;
                }
            }
            TyValue base;
            /* Large compiler strings are commonly replaced on a plain local
             * variable (for example, while assembling the native lexer). A
             * A retained receiver shares immutable backing storage without
             * copying the complete string. The linear replace result is
             * newly allocated and never mutates that shared receiver. */
            const TyValue *replace_receiver = NULL;
            if (method_name_is(expr, "replace") && expr->left && expr->left->kind == TY_EXPR_VAR) {
                replace_receiver = ty_frame_lookup_const(frame, expr->left->text.data);
            }
            if (replace_receiver && replace_receiver->kind == TY_VALUE_STRING) {
                base = ty_value_retain(replace_receiver);
            } else if (ty_eval_expr(expr->left, frame, &base) != 0) {
                return -1;
            }
            if (range_value_is(&base) && (method_name_is(expr, "count") || method_name_is(expr, "index"))) {
                if (expr->children.len != 1) {
                    ty_value_free(&base);
                    return -1;
                }
                TyValue needle = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &needle) != 0 || needle.kind != TY_VALUE_INT) {
                    ty_value_free(&needle); ty_value_free(&base); return -1;
                }
                int64_t length = 0;
                if (!range_value_length(&base, &length)) { ty_value_free(&needle); ty_value_free(&base); return -1; }
                int64_t start = 0, stop = length;
                int64_t found = -1;
                for (int64_t i = start; i < stop; i++) {
                    TyValue item = ty_none();
                    if (!range_value_at(&base, i, &item)) continue;
                    if (item.as.i == needle.as.i) { found = i; ty_value_free(&item); break; }
                    ty_value_free(&item);
                }
                ty_value_free(&needle); ty_value_free(&base);
                if (method_name_is(expr, "count")) *out = ty_int(found < 0 ? 0 : 1);
                else if (found < 0) { pending_raise_set(frame ? frame->context : NULL, ty_string_value(ty_string_from_cstr("ValueError: range object.index(x): x not in range"))); return -1; }
                else *out = ty_int(found);
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && method_name_is(expr, "count") && expr->children.len == 1) {
                TyValue needle = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &needle) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                size_t count = 0;
                for (size_t i = 0; i < base.as.list->len; i++) {
                    if (value_equal_shallow(&base.as.list->items[i], &needle)) count++;
                }
                ty_value_free(&needle);
                ty_value_free(&base);
                *out = ty_int((int64_t)count);
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && method_name_is(expr, "index") && expr->children.len >= 1 && expr->children.len <= 3) {
                TyValue needle = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &needle) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                int64_t start = 0;
                int64_t stop = (int64_t)base.as.list->len;
                TyValue bound = ty_none();
                if (expr->children.len >= 2) {
                    if (ty_eval_expr(expr->children.items[1], frame, &bound) != 0 || bound.kind != TY_VALUE_INT) {
                        ty_value_free(&bound);
                        ty_value_free(&needle);
                        ty_value_free(&base);
                        return -1;
                    }
                    start = bound.as.i;
                    ty_value_free(&bound);
                }
                if (expr->children.len == 3) {
                    if (ty_eval_expr(expr->children.items[2], frame, &bound) != 0 || bound.kind != TY_VALUE_INT) {
                        ty_value_free(&bound);
                        ty_value_free(&needle);
                        ty_value_free(&base);
                        return -1;
                    }
                    stop = bound.as.i;
                    ty_value_free(&bound);
                }
                if (start < 0) start += (int64_t)base.as.list->len;
                if (stop < 0) stop += (int64_t)base.as.list->len;
                if (start < 0) start = 0;
                if (stop > (int64_t)base.as.list->len) stop = (int64_t)base.as.list->len;
                if (start > stop) start = stop;
                int64_t found = -1;
                for (int64_t i = start; i < stop; i++) {
                    if (value_equal_shallow(&base.as.list->items[i], &needle)) {
                        found = i;
                        break;
                    }
                }
                ty_value_free(&bound);
                ty_value_free(&needle);
                ty_value_free(&base);
                if (found < 0) return -1;
                *out = ty_int(found);
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "get") &&
                expr->children.len >= 1 && expr->children.len <= 2) {
                TyValue key = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &key) != 0 || key.kind != TY_VALUE_STRING) {
                    ty_value_free(&key);
                    ty_value_free(&base);
                    return -1;
                }
                TyValue result = ty_none();
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    TyDictEntry *item = &base.as.dict->items[i];
                    if (item->key.len == key.as.s->len &&
                        memcmp(item->key.data, key.as.s->data, key.as.s->len) == 0) {
                        result = ty_value_clone(item->value);
                        break;
                    }
                }
                if (result.kind == TY_VALUE_NONE && expr->children.len == 2) {
                    ty_value_free(&result);
                    if (ty_eval_expr(expr->children.items[1], frame, &result) != 0) {
                        ty_value_free(&key);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&key);
                ty_value_free(&base);
                *out = result;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "values") && expr->children.len == 0) {
                TyValue values = ty_list();
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    if (ty_list_append(&values, ty_value_clone(base.as.dict->items[i].value)) != 0) {
                        ty_value_free(&values);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                *out = values;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "pop") &&
                call_positional_count(expr) >= 1 && call_positional_count(expr) <= 2) {
                TyValue key = ty_none();
                const TyExpr *key_expr = call_positional_child(expr, 0);
                if (!key_expr || ty_eval_expr(key_expr, frame, &key) != 0 || key.kind != TY_VALUE_STRING) {
                    ty_value_free(&key);
                    ty_value_free(&base);
                    return -1;
                }
                size_t found = base.as.dict->len;
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    TyDictEntry *entry = &base.as.dict->items[i];
                    if (entry->key.len == key.as.s->len && memcmp(entry->key.data, key.as.s->data, key.as.s->len) == 0) {
                        found = i;
                        break;
                    }
                }
                ty_value_free(&key);
                if (found == base.as.dict->len) {
                    if (call_positional_count(expr) == 2) {
                        TyValue fallback = ty_none();
                        if (ty_eval_expr(call_positional_child(expr, 1), frame, &fallback) != 0) {
                            ty_value_free(&fallback);
                            ty_value_free(&base);
                            return -1;
                        }
                        ty_value_free(&base);
                        *out = fallback;
                        return 0;
                    }
                    ty_value_free(&base);
                    return -1;
                }
                TyValue result = ty_value_clone(base.as.dict->items[found].value);
                TyValue replacement = ty_dict();
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    if (i == found) continue;
                    if (ty_dict_set(&replacement, base.as.dict->items[i].key.data,
                                    ty_value_clone(base.as.dict->items[i].value)) != 0) {
                        ty_value_free(&result);
                        ty_value_free(&replacement);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                base = replacement;
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name)) &&
                    ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                    ty_value_free(&result);
                    ty_value_free(&replacement);
                    ty_value_free(&base);
                    return -1;
                }
                ty_value_free(&base);
                *out = result;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "setdefault") &&
                call_positional_count(expr) >= 1 && call_positional_count(expr) <= 2) {
                TyValue key = ty_none();
                if (ty_eval_expr(call_positional_child(expr, 0), frame, &key) != 0 || key.kind != TY_VALUE_STRING) {
                    ty_value_free(&key);
                    ty_value_free(&base);
                    return -1;
                }
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    TyDictEntry *entry = &base.as.dict->items[i];
                    if (entry->key.len == key.as.s->len && memcmp(entry->key.data, key.as.s->data, key.as.s->len) == 0) {
                        *out = ty_value_clone(entry->value);
                        ty_value_free(&key);
                        ty_value_free(&base);
                        return 0;
                    }
                }
                TyValue value = ty_none();
                if (call_positional_count(expr) == 2 && ty_eval_expr(call_positional_child(expr, 1), frame, &value) != 0) {
                    ty_value_free(&key);
                    ty_value_free(&base);
                    ty_value_free(&value);
                    return -1;
                }
                if (ty_dict_set(&base, key.as.s->data, ty_value_clone(&value)) != 0) {
                    ty_value_free(&key);
                    ty_value_free(&base);
                    ty_value_free(&value);
                    return -1;
                }
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name)) &&
                    ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                    ty_value_free(&key);
                    ty_value_free(&base);
                    ty_value_free(&value);
                    return -1;
                }
                ty_value_free(&key);
                ty_value_free(&base);
                *out = value;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "clear") && expr->children.len == 0) {
                TyValue replacement = ty_dict();
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name)) &&
                    ty_frame_set_local(frame, base_name, ty_value_clone(&replacement)) != 0) {
                    ty_value_free(&replacement);
                    ty_value_free(&base);
                    return -1;
                }
                ty_value_free(&replacement);
                ty_value_free(&base);
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "copy") && expr->children.len == 0) {
                TyValue copy = ty_dict();
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    if (ty_dict_set(&copy, base.as.dict->items[i].key.data,
                                    ty_value_clone(base.as.dict->items[i].value)) != 0) {
                        ty_value_free(&copy);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                *out = copy;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "popitem") && expr->children.len == 0) {
                if (base.as.dict->len == 0) {
                    ty_value_free(&base);
                    return -1;
                }
                size_t found = base.as.dict->len - 1;
                TyValue key = ty_string_value(ty_string_from_cstr(base.as.dict->items[found].key.data));
                TyValue value = ty_value_clone(base.as.dict->items[found].value);
                TyValue result = ty_list();
                if (ty_list_append(&result, key) != 0 || ty_list_append(&result, value) != 0) {
                    ty_value_free(&result);
                    ty_value_free(&base);
                    return -1;
                }
                TyValue replacement = ty_dict();
                for (size_t i = 0; i < found; i++) {
                    if (ty_dict_set(&replacement, base.as.dict->items[i].key.data,
                                    ty_value_clone(base.as.dict->items[i].value)) != 0) {
                        ty_value_free(&result);
                        ty_value_free(&replacement);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name)) &&
                    ty_frame_set_local(frame, base_name, ty_value_clone(&replacement)) != 0) {
                    ty_value_free(&result);
                    ty_value_free(&replacement);
                    ty_value_free(&base);
                    return -1;
                }
                ty_value_free(&replacement);
                ty_value_free(&base);
                *out = result;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "fromkeys") &&
                call_positional_count(expr) >= 1 && call_positional_count(expr) <= 2) {
                TyValue keys = ty_none();
                if (ty_eval_expr(call_positional_child(expr, 0), frame, &keys) != 0) {
                    ty_value_free(&keys);
                    ty_value_free(&base);
                    return -1;
                }
                TyValue value = ty_none();
                if (call_positional_count(expr) == 2 && ty_eval_expr(call_positional_child(expr, 1), frame, &value) != 0) {
                    ty_value_free(&keys);
                    ty_value_free(&base);
                    ty_value_free(&value);
                    return -1;
                }
                TyValue result = ty_dict();
                if (keys.kind == TY_VALUE_LIST) {
                    for (size_t i = 0; i < keys.as.list->len; i++) {
                        if (keys.as.list->items[i].kind != TY_VALUE_STRING || ty_dict_set(&result, keys.as.list->items[i].as.s->data, ty_value_clone(&value)) != 0) {
                            ty_value_free(&keys); ty_value_free(&value); ty_value_free(&result); ty_value_free(&base); return -1;
                        }
                    }
                }
                ty_value_free(&keys);
                ty_value_free(&value);
                ty_value_free(&base);
                *out = result;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "update") && call_positional_count(expr) <= 1) {
                if (ty_value_make_unique(&base) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                const TyExpr *other_expr = call_positional_child(expr, 0);
                if (other_expr) {
                    TyValue other = ty_none();
                    if (ty_eval_expr(other_expr, frame, &other) != 0 || other.kind != TY_VALUE_DICT) {
                        ty_value_free(&other);
                        ty_value_free(&base);
                        return -1;
                    }
                    for (size_t i = 0; i < other.as.dict->len; i++) {
                        TyDictEntry *entry = &other.as.dict->items[i];
                        if (ty_dict_set(&base, entry->key.data, ty_value_clone(entry->value)) != 0) {
                            ty_value_free(&other);
                            ty_value_free(&base);
                            return -1;
                        }
                    }
                    ty_value_free(&other);
                }
                for (size_t i = 0; i < expr->children.len; i++) {
                    const TyExpr *child = expr->children.items[i];
                    if (child->kind != TY_EXPR_KWARG) continue;
                    TyValue value = ty_none();
                    if (ty_eval_expr(child->left, frame, &value) != 0 || ty_dict_set(&base, child->text.data, value) != 0) {
                        ty_value_free(&value);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name)) &&
                    ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                ty_value_free(&base);
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && method_name_is(expr, "reverse") && expr->children.len == 0) {
                if (ty_value_make_unique(&base) != 0) return -1;
                for (size_t i = 0, j = base.as.list->len ? base.as.list->len - 1 : 0; i < j; i++, j--) {
                    TyValue swap = base.as.list->items[i];
                    base.as.list->items[i] = base.as.list->items[j];
                    base.as.list->items[j] = swap;
                }
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                    if (ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && method_name_is(expr, "sort") &&
                expr->children.len <= 2) {
                bool reverse = false;
                const TyExpr *key_expr = call_kwarg_child(expr, "key");
                const TyExpr *reverse_expr = call_kwarg_child(expr, "reverse");
                if (!key_expr && expr->children.len >= 1) key_expr = call_positional_child(expr, 0);
                if (!reverse_expr && expr->children.len >= 2) reverse_expr = call_positional_child(expr, 1);
                if (key_expr && key_expr->kind != TY_EXPR_LAMBDA && key_expr->kind != TY_EXPR_NONE) {
                    ty_value_free(&base);
                    return -1;
                }
                if (reverse_expr) {
                    TyValue flag = ty_none();
                    if (ty_eval_expr(reverse_expr, frame, &flag) != 0 || flag.kind != TY_VALUE_BOOL) {
                        ty_value_free(&flag);
                        ty_value_free(&base);
                        return -1;
                    }
                    reverse = flag.as.b;
                    ty_value_free(&flag);
                }
                if (ty_value_make_unique(&base) != 0) return -1;
                for (size_t i = 0; i < base.as.list->len; i++) {
                    for (size_t j = i + 1; j < base.as.list->len; j++) {
                        TyValue left_key = ty_value_clone(&base.as.list->items[i]);
                        TyValue right_key = ty_value_clone(&base.as.list->items[j]);
                        if (key_expr && key_expr->kind == TY_EXPR_LAMBDA) {
                            ty_value_free(&left_key);
                            ty_value_free(&right_key);
                            left_key = ty_none();
                            right_key = ty_none();
                            if (eval_lambda_key(key_expr, frame, &base.as.list->items[i], &left_key) != 0 ||
                                eval_lambda_key(key_expr, frame, &base.as.list->items[j], &right_key) != 0) {
                                ty_value_free(&left_key);
                                ty_value_free(&right_key);
                                ty_value_free(&base);
                                return -1;
                            }
                        }
                        int cmp = 0;
                        if (compare_values(&left_key, &right_key, &cmp) != 0) {
                            ty_value_free(&left_key);
                            ty_value_free(&right_key);
                            ty_value_free(&base);
                            return -1;
                        }
                        ty_value_free(&left_key);
                        ty_value_free(&right_key);
                        if ((!reverse && cmp > 0) || (reverse && cmp < 0)) {
                            TyValue swap = base.as.list->items[i];
                            base.as.list->items[i] = base.as.list->items[j];
                            base.as.list->items[j] = swap;
                        }
                    }
                }
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                    if (ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_STRING && method_name_is(expr, "strip") && expr->children.len == 0) {
                *out = ty_string_value(ty_string_strip(value_string_span(&base)));
                ty_value_free(&base);
                return 0;
            }
            /* Keep the bootstrap implementation of find() native as well.
             * The compiler's streamed writer uses it to locate a small
             * assembly template inside multi-megabyte fragments; evaluating
             * the portable Tyrion helper there would re-enter the interpreter
             * and lose the fast path. */
            if (base.kind == TY_VALUE_STRING && method_name_is(expr, "find") &&
                call_positional_count(expr) >= 1 && call_positional_count(expr) <= 3) {
                TyValue needle = ty_none();
                if (ty_eval_expr(call_positional_child(expr, 0), frame, &needle) != 0 ||
                    needle.kind != TY_VALUE_STRING) {
                    ty_value_free(&needle);
                    ty_value_free(&base);
                    return -1;
                }
                int64_t length = (int64_t)base.as.s->len;
                int64_t start = 0;
                int64_t end = length;
                if (call_positional_count(expr) >= 2) {
                    TyValue value = ty_none();
                    if (ty_eval_expr(call_positional_child(expr, 1), frame, &value) != 0 ||
                        value.kind != TY_VALUE_INT) {
                        ty_value_free(&value);
                        ty_value_free(&needle);
                        ty_value_free(&base);
                        return -1;
                    }
                    start = value.as.i;
                    ty_value_free(&value);
                }
                if (call_positional_count(expr) == 3) {
                    TyValue value = ty_none();
                    if (ty_eval_expr(call_positional_child(expr, 2), frame, &value) != 0 ||
                        value.kind != TY_VALUE_INT) {
                        ty_value_free(&value);
                        ty_value_free(&needle);
                        ty_value_free(&base);
                        return -1;
                    }
                    end = value.as.i;
                    ty_value_free(&value);
                }
                if (start < 0) start = start + length;
                if (end < 0) end = end + length;
                if (start < 0) start = 0;
                if (start > length) start = length;
                if (end < 0) end = 0;
                if (end > length) end = length;
                int64_t found = -1;
                if (start <= end && needle.as.s->len <= (size_t)(end - start)) {
                    if (needle.as.s->len == 0) {
                        found = start;
                    } else {
                        int64_t cursor = start;
                        while (cursor <= end - (int64_t)needle.as.s->len) {
                            if (memcmp(base.as.s->data + cursor, needle.as.s->data, needle.as.s->len) == 0) {
                                found = cursor;
                                break;
                            }
                            cursor++;
                        }
                    }
                }
                ty_value_free(&needle);
                ty_value_free(&base);
                *out = ty_int(found);
                return 0;
            }
            /* The portable Tyrion implementation is intentionally simple,
             * but the bootstrap compiler applies replace() to multi-megabyte
             * generated assembly.  Repeated `result = result + ...` turns
             * that into quadratic copying and can fail before the native
             * successor is emitted.  Keep the same bounded semantics while
             * constructing the result in one allocation here. */
            if (base.kind == TY_VALUE_STRING && method_name_is(expr, "replace") &&
                call_positional_count(expr) >= 2 && call_positional_count(expr) <= 3) {
                TyValue old = ty_none();
                TyValue replacement = ty_none();
                const TyExpr *old_expr = call_positional_child(expr, 0);
                const TyExpr *replacement_expr = call_positional_child(expr, 1);
                if (!old_expr || !replacement_expr || ty_eval_expr(old_expr, frame, &old) != 0 ||
                    ty_eval_expr(replacement_expr, frame, &replacement) != 0 ||
                    old.kind != TY_VALUE_STRING || replacement.kind != TY_VALUE_STRING || old.as.s->len == 0) {
                    ty_value_free(&old);
                    ty_value_free(&replacement);
                    ty_value_free(&base);
                    return -1;
                }
                int64_t limit = -1;
                if (call_positional_count(expr) == 3) {
                    TyValue limit_value = ty_none();
                    if (ty_eval_expr(call_positional_child(expr, 2), frame, &limit_value) != 0 || limit_value.kind != TY_VALUE_INT) {
                        ty_value_free(&limit_value);
                        ty_value_free(&old);
                        ty_value_free(&replacement);
                        ty_value_free(&base);
                        return -1;
                    }
                    limit = limit_value.as.i;
                    ty_value_free(&limit_value);
                }
                size_t matches = 0;
                size_t cursor = 0;
                while (cursor + old.as.s->len <= base.as.s->len && (limit < 0 || (int64_t)matches < limit)) {
                    if (memcmp(base.as.s->data + cursor, old.as.s->data, old.as.s->len) == 0) {
                        matches++;
                        cursor += old.as.s->len;
                    } else {
                        cursor++;
                    }
                }
                size_t result_len = base.as.s->len;
                if (matches > 0) {
                    size_t removed = matches * old.as.s->len;
                    if (replacement.as.s->len >= old.as.s->len) {
                        size_t added = matches * (replacement.as.s->len - old.as.s->len);
                        if (result_len > SIZE_MAX - added) {
                            ty_value_free(&old); ty_value_free(&replacement); ty_value_free(&base); return -1;
                        }
                        result_len += added;
                    } else {
                        result_len -= removed - matches * replacement.as.s->len;
                    }
                }
                TyString result_text = {0};
                result_text.data = (char *)malloc(result_len + 1u);
                result_text.len = result_len;
                if (!result_text.data) {
                    ty_value_free(&old); ty_value_free(&replacement); ty_value_free(&base); return -1;
                }
                size_t source = 0;
                size_t destination = 0;
                size_t replaced = 0;
                while (source < base.as.s->len) {
                    if (source + old.as.s->len <= base.as.s->len &&
                        (limit < 0 || (int64_t)replaced < limit) &&
                        memcmp(base.as.s->data + source, old.as.s->data, old.as.s->len) == 0) {
                        memcpy(result_text.data + destination, replacement.as.s->data, replacement.as.s->len);
                        destination += replacement.as.s->len;
                        source += old.as.s->len;
                        replaced++;
                    } else {
                        result_text.data[destination++] = base.as.s->data[source++];
                    }
                }
                result_text.len = destination;
                result_text.data[destination] = '\0';
                ty_value_free(&old);
                ty_value_free(&replacement);
                ty_value_free(&base);
                *out = ty_string_value(result_text);
                return 0;
            }
            if (base.kind == TY_VALUE_STRING && method_name_is(expr, "split") && expr->children.len == 1) {
                TyValue sep = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &sep) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                TyString sep_text = value_to_string(&sep);
                ty_value_free(&sep);
                int rc = split_string_value(value_string_span(&base), sep_text, out);
                ty_string_free(&sep_text);
                ty_value_free(&base);
                return rc;
            }
            if (base.kind == TY_VALUE_STRING && method_name_is(expr, "endswith") && expr->children.len == 1) {
                TyValue suffix = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &suffix) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                TyString suffix_text = value_to_string(&suffix);
                ty_value_free(&suffix);
                *out = ty_bool(ty_string_ends_with(value_string_span(&base), suffix_text));
                ty_string_free(&suffix_text);
                ty_value_free(&base);
                return 0;
            }
            if (base.kind == TY_VALUE_STRING && method_name_is(expr, "startswith") && expr->children.len == 1) {
                TyValue prefix = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &prefix) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                TyString prefix_text = value_to_string(&prefix);
                ty_value_free(&prefix);
                *out = ty_bool(ty_string_starts_with(value_string_span(&base), prefix_text));
                ty_string_free(&prefix_text);
                ty_value_free(&base);
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && (method_name_is(expr, "append") || method_name_is(expr, "add")) && expr->children.len == 1) {
                TyValue item = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &item) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                char base_name[256];
                /* A method receiver which is a local name is evaluated as a
                 * retained value. Making that temporary receiver unique would
                 * therefore detach even when the frame is its sole owner.
                 * That turns a simple `rows.append(row)` loop into a deep copy
                 * of every previously appended row on every turn.
                 *
                 * Borrow the local owner after dropping the temporary retain.
                 * ty_list_append still detaches when a real alias exists, so
                 * this preserves copy-on-write semantics for `alias = rows`;
                 * it merely avoids inventing an alias for a direct-local
                 * receiver. Globals intentionally retain the replacement path:
                 * an unqualified method mutation in a function must not mutate
                 * a global binding in place. */
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                    TyValue *local_base = ty_env_get(&frame->locals, base_name);
                    if (local_base && local_base->kind == TY_VALUE_LIST &&
                        local_base->as.list == base.as.list) {
                        ty_value_free(&base);
                        if (ty_list_append(local_base, item) != 0) {
                            ty_value_free(&item);
                            return -1;
                        }
                        *out = ty_value_retain(local_base);
                        if (local_base->kind != TY_VALUE_NONE && out->kind == TY_VALUE_NONE) return -1;
                        return 0;
                    }
                }
                if (ty_value_make_unique(&base) != 0 || ty_list_append(&base, item) != 0) {
                    ty_value_free(&item);
                    ty_value_free(&base);
                    return -1;
                }
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                    if (frame_set_iteration_value(frame, base_name, &base) != 0) {
                        ty_value_free(&base);
                        return -1;
                    }
                }
                *out = base;
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && method_name_is(expr, "insert") && expr->children.len == 2) {
                TyValue index = ty_none();
                TyValue item = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &index) != 0 || index.kind != TY_VALUE_INT ||
                    ty_eval_expr(expr->children.items[1], frame, &item) != 0) {
                    ty_value_free(&index);
                    ty_value_free(&item);
                    ty_value_free(&base);
                    return -1;
                }
                int64_t position = index.as.i;
                ty_value_free(&index);
                size_t old_len = base.as.list->len;
                if (position < 0) position += (int64_t)old_len;
                if (position < 0) position = 0;
                if ((uint64_t)position > old_len) position = (int64_t)old_len;
                if (ty_value_make_unique(&base) != 0 || ty_list_append(&base, ty_none()) != 0) {
                    ty_value_free(&item);
                    ty_value_free(&base);
                    return -1;
                }
                size_t insert_at = (size_t)position;
                if (insert_at < old_len) {
                    memmove(&base.as.list->items[insert_at + 1], &base.as.list->items[insert_at],
                            (old_len - insert_at) * sizeof(TyValue));
                }
                base.as.list->items[insert_at] = item;
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name)) &&
                    frame_set_iteration_value(frame, base_name, &base) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                *out = base;
                return 0;
            }
            if (base.kind == TY_VALUE_LIST && method_name_is(expr, "remove") && expr->children.len == 1) {
                TyValue needle = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &needle) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                if (ty_value_make_unique(&base) != 0) {
                    ty_value_free(&needle);
                    return -1;
                }
                for (size_t i = 0; i < base.as.list->len; i++) {
                    if (value_equal_shallow(&base.as.list->items[i], &needle)) {
                        if (ty_list_remove_at(&base, i, NULL) != 0) {
                            ty_value_free(&needle);
                            ty_value_free(&base);
                            return -1;
                        }
                        break;
                    }
                }
                ty_value_free(&needle);
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                    if (ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                        ty_value_free(&base);
                        return -1;
                    }
                }
                *out = base;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "keys") && expr->children.len == 0) {
                TyValue keys = ty_list();
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    if (ty_list_append(&keys, ty_string_value(ty_string_copy(base.as.dict->items[i].key.data, base.as.dict->items[i].key.len))) != 0) {
                        ty_value_free(&keys);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                *out = keys;
                return 0;
            }
            if (base.kind == TY_VALUE_DICT && method_name_is(expr, "items") && expr->children.len == 0) {
                TyValue items = ty_list();
                for (size_t i = 0; i < base.as.dict->len; i++) {
                    TyValue pair = ty_list();
                    if (ty_list_append(&pair, ty_string_value(ty_string_copy(base.as.dict->items[i].key.data, base.as.dict->items[i].key.len))) != 0 ||
                        ty_list_append(&pair, ty_value_clone(base.as.dict->items[i].value)) != 0 ||
                        ty_list_append(&items, pair) != 0) {
                        ty_value_free(&pair);
                        ty_value_free(&items);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&base);
                *out = items;
                return 0;
            }
            if (base.kind == TY_VALUE_FILE && method_name_is(expr, "read") && (expr->children.len == 0 || expr->children.len == 1)) {
                size_t max_len = 0;
                bool has_max = false;
                if (expr->children.len == 1) {
                    TyValue count = ty_none();
                    if (ty_eval_expr(expr->children.items[0], frame, &count) != 0 || count.kind != TY_VALUE_INT || count.as.i < 0) {
                        ty_value_free(&count);
                        ty_value_free(&base);
                        return -1;
                    }
                    max_len = (size_t)count.as.i;
                    has_max = true;
                    ty_value_free(&count);
                }
                size_t next_offset = base.as.file.offset;
                int rc = read_file_text_at(&base.as.file, max_len, has_max, out, &next_offset);
                if (rc == 0) {
                    base.as.file.offset = next_offset;
                    char base_name[256];
                    if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                        if (ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                            ty_value_free(&base);
                            ty_value_free(out);
                            return -1;
                        }
                    }
                }
                if (rc != 0) pending_compiler_file_failure(frame ? frame->context : NULL, "read-failed", &base.as.file.path);
                ty_value_free(&base);
                return rc;
            }
            if (base.kind == TY_VALUE_FILE && method_name_is(expr, "write") && expr->children.len == 1) {
                TyValue text = ty_none();
                if (ty_eval_expr(expr->children.items[0], frame, &text) != 0) {
                    ty_value_free(&base);
                    return -1;
                }
                TyString text_value = value_to_string(&text);
                ty_value_free(&text);
                int rc = text_value.data ? write_file_text(base.as.file.path, base.as.file.mode, text_value) : -1;
                ty_string_free(&text_value);
                if (rc != 0) pending_compiler_file_failure(frame ? frame->context : NULL, "write-failed", &base.as.file.path);
                ty_value_free(&base);
                if (rc != 0) return -1;
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_FILE && method_name_is(expr, "flush") && expr->children.len == 0) {
                ty_value_free(&base);
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_FILE && method_name_is(expr, "seek") && (expr->children.len == 1 || expr->children.len == 2)) {
                TyValue offset = ty_none();
                TyValue whence = ty_int(0);
                if (ty_eval_expr(expr->children.items[0], frame, &offset) != 0 || offset.kind != TY_VALUE_INT) {
                    ty_value_free(&offset);
                    ty_value_free(&whence);
                    ty_value_free(&base);
                    return -1;
                }
                if (expr->children.len == 2) {
                    ty_value_free(&whence);
                    if (ty_eval_expr(expr->children.items[1], frame, &whence) != 0 || whence.kind != TY_VALUE_INT) {
                        ty_value_free(&offset);
                        ty_value_free(&whence);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                if (whence.as.i == 0) base.as.file.offset = offset.as.i < 0 ? 0 : (size_t)offset.as.i;
                else if (whence.as.i == 1) base.as.file.offset = offset.as.i < 0 && (size_t)(-offset.as.i) > base.as.file.offset ? 0 : base.as.file.offset + (size_t)offset.as.i;
                char base_name[256];
                if (expr_var_name_copy(expr->left, base_name, sizeof(base_name))) {
                    if (ty_frame_set_local(frame, base_name, ty_value_clone(&base)) != 0) {
                        ty_value_free(&offset);
                        ty_value_free(&whence);
                        ty_value_free(&base);
                        return -1;
                    }
                }
                ty_value_free(&offset);
                ty_value_free(&whence);
                ty_value_free(&base);
                *out = ty_none();
                return 0;
            }
            if (base.kind == TY_VALUE_OBJECT && base.as.object) {
                char method_name[512];
                snprintf(method_name, sizeof(method_name), "%s.%s", base.as.object->class_name.data ? base.as.object->class_name.data : "", expr->text.data ? expr->text.data : "");
                if (!context || !context->tokens || !context->program || !context->statements || !ty_program_find_function(context->program, method_name)) {
                    ty_value_free(&base);
                    return -1;
                }
                size_t argc = expr->children.len + 1u;
                TyValue *args = (TyValue *)calloc(argc, sizeof(TyValue));
                bool *supplied = (bool *)calloc(argc, sizeof(bool));
                bool *owned = (bool *)calloc(argc, sizeof(bool));
                if (!args || !supplied || !owned) {
                    free(args);
                    free(supplied);
                    free(owned);
                    ty_value_free(&base);
                    return -1;
                }
                args[0] = base;
                supplied[0] = true;
                for (size_t i = 0; i < expr->children.len; i++) {
                    args[i + 1] = ty_none();
                    if (eval_call_argument(expr->children.items[i], frame, &args[i + 1], &owned[i + 1]) != 0) {
                        free_call_arguments(args, owned, i + 2);
                        free(args);
                        free(supplied);
                        free(owned);
                        ty_value_free(&base);
                        return -1;
                    }
                    supplied[i + 1] = true;
                }
                int rc = execute_function_with_bound_args(context, method_name, args, supplied, argc, out);
                free_call_arguments(args, owned, argc);
                free(args);
                free(supplied);
                free(owned);
                ty_value_free(&base);
                return rc;
            }
            ty_value_free(&base);
            return -1;
        }
        default: return -1;
    }
}

static int eval_text(TyFrame *frame, const char *text, TyValue *out) {
    TyExpr *expr = NULL;
    if (ty_parse_expression_text(text, &expr) != 0) return -1;
    int rc = ty_eval_expr(expr, frame, out);
    ty_expr_free(expr);
    return rc;
}

static TyExecResult exec_ok(void) {
    TyExecResult result;
    result.signal = TY_EXEC_OK;
    result.value = ty_none();
    return result;
}

static TyExecResult exec_signal(TyExecSignal signal, TyValue value) {
    TyExecResult result;
    result.signal = signal;
    result.value = value;
    return result;
}

static void pending_raise_set(TyEvalContext *context, TyValue value) {
    if (!context) {
        if (g_has_last_raise) ty_value_free(&g_last_raise);
        g_last_raise = value;
        g_has_last_raise = true;
        return;
    }
    if (context->has_pending_raise) ty_value_free(&context->pending_raise);
    context->pending_raise = value;
    context->has_pending_raise = true;
}

static bool pending_raise_take(TyEvalContext *context, TyValue *out) {
    if (!context || !context->has_pending_raise || !out) return false;
    *out = context->pending_raise;
    context->pending_raise = ty_none();
    context->has_pending_raise = false;
    return true;
}

static void publish_context_raise(TyEvalContext *context) {
    TyValue raised = ty_none();
    if (pending_raise_take(context, &raised)) pending_raise_set(NULL, raised);
}

static void clear_last_raise(void) {
    if (g_has_last_raise) ty_value_free(&g_last_raise);
    g_last_raise = ty_none();
    g_has_last_raise = false;
}

bool ty_take_pending_raise_text(char *out, size_t cap) {
    if (!out || cap == 0) return false;
    TyValue raised = ty_none();
    if (!g_has_last_raise) return false;
    raised = g_last_raise;
    g_last_raise = ty_none();
    g_has_last_raise = false;
    TyString text = value_to_string(&raised);
    ty_value_free(&raised);
    if (!text.data) {
        out[0] = '\0';
        return true;
    }
    size_t n = text.len < cap - 1u ? text.len : cap - 1u;
    memcpy(out, text.data, n);
    out[n] = '\0';
    ty_string_free(&text);
    return true;
}

static int eval_token_expr(const TyTokenList *tokens, size_t start, size_t end, TyFrame *frame, TyValue *out) {
    if (frame && frame->context && frame->context->statements) {
        const TyExpr *cached = NULL;
        if (ty_statement_expression_cached(tokens, frame->context->statements, start, end, &cached) != 0) return -1;
        return ty_eval_expr(cached, frame, out);
    }
    TyExpr *expr = NULL;
    if (ty_parse_expression_tokens(tokens, start, end, &expr) != 0) return -1;
    int rc = ty_eval_expr(expr, frame, out);
    ty_expr_free(expr);
    return rc;
}

static int token_to_cstr(const TyToken *token, char *out, size_t cap);

static int assign_simple_name(const TyTokenList *tokens, const TyStmt *stmt, TyFrame *frame) {
    if (stmt->token_start >= stmt->token_end ||
        (tokens->items[stmt->token_start].kind != TY_TOKEN_IDENTIFIER &&
         tokens->items[stmt->token_start].kind != TY_TOKEN_STAR)) {
        return -1;
    }
    size_t eq = ty_tokens_assignment_eq(tokens, stmt->token_start, stmt->token_end);
    if (eq >= stmt->token_end) return -1;
    bool augmented_floor = tokens->items[eq].kind == TY_TOKEN_FLOOREQ;
    bool augmented_pow = tokens->items[eq].kind == TY_TOKEN_POWEQ;
    bool augmented_union = tokens->items[eq].kind == TY_TOKEN_PIPEEQ;
    bool augmented_amp = tokens->items[eq].kind == TY_TOKEN_AMPEQ;
    bool augmented_caret = tokens->items[eq].kind == TY_TOKEN_CARETEQ;
    bool augmented_lshift = tokens->items[eq].kind == TY_TOKEN_LSHIFTEQ;
    bool augmented_rshift = tokens->items[eq].kind == TY_TOKEN_RSHIFTEQ;
    bool augmented_add = tokens->items[eq].kind == TY_TOKEN_PLUSEQ ||
                         (eq > stmt->token_start && tokens->items[eq - 1].kind == TY_TOKEN_PLUS);
    bool augmented_sub = eq > stmt->token_start && tokens->items[eq - 1].kind == TY_TOKEN_MINUS;
    size_t lhs_end = (tokens->items[eq].kind == TY_TOKEN_PLUSEQ) ? eq :
                     ((augmented_add || augmented_sub) ? eq - 1 : eq);
    bool unpack_lhs = false;
    for (size_t i = stmt->token_start; i < lhs_end; i++) {
        if (tokens->items[i].kind == TY_TOKEN_COMMA || tokens->items[i].kind == TY_TOKEN_STAR) {
            unpack_lhs = true;
            break;
        }
    }
    if (!augmented_add && !augmented_sub && !unpack_lhs &&
        lhs_end == stmt->token_start + 1 &&
        tokens->items[stmt->token_start].kind == TY_TOKEN_IDENTIFIER &&
        eq + 2 < stmt->token_end &&
        tokens->items[eq + 1].kind == TY_TOKEN_IDENTIFIER &&
        tokens->items[eq + 2].kind == TY_TOKEN_PLUS &&
        tokens->items[stmt->token_start].len == tokens->items[eq + 1].len &&
        memcmp(tokens->items[stmt->token_start].lexeme, tokens->items[eq + 1].lexeme, tokens->items[stmt->token_start].len) == 0) {
        char append_name[256];
        if (token_to_cstr(&tokens->items[stmt->token_start], append_name, sizeof(append_name)) != 0) {
            return -1;
        }
        TyValue *old = ty_frame_lookup(frame, append_name);
        if (old && old->kind == TY_VALUE_STRING) {
            TyValue rhs = ty_none();
            if (eval_token_expr(tokens, eq + 3, stmt->token_end, frame, &rhs) != 0) {
                if (!frame->context || !frame->context->has_pending_raise) {
                    pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr("string builder RHS evaluation failed")));
                }
                return -1;
            }
            TyString rhs_text = value_to_string(&rhs);
            ty_value_free(&rhs);
            if (!rhs_text.data) {
                ty_string_free(&rhs_text);
                pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr("string builder RHS conversion failed")));
                return -1;
            }
            if (rhs_text.len > SIZE_MAX - old->as.s->len - 1u) {
                ty_string_free(&rhs_text);
                pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr("string builder size overflow")));
                return -1;
            }
            if (ty_value_make_unique(old) != 0) {
                ty_string_free(&rhs_text);
                pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr("string builder detach failed")));
                return -1;
            }
            size_t grown_len = old->as.s->len + rhs_text.len + 1u;
            char *grown = (char *)realloc(old->as.s->data, grown_len);
            if (!grown) {
                ty_string_free(&rhs_text);
                pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr("string builder allocation failed")));
                return -1;
            }
            ty_runtime_stats_note_string_growth(old->as.s->len);
            old->as.s->data = grown;
            memcpy(old->as.s->data + old->as.s->len, rhs_text.data, rhs_text.len);
            old->as.s->len += rhs_text.len;
            old->as.s->data[old->as.s->len] = '\0';
            ty_string_free(&rhs_text);
            return 0;
        }
    }
    TyValue value = ty_none();
    size_t rhs_start = eq + 1;
    if ((augmented_add || augmented_sub) && tokens->items[eq].kind == TY_TOKEN_EQ) rhs_start = eq + 1;
    if (eval_token_expr(tokens, rhs_start, stmt->token_end, frame, &value) != 0) {
        if (!frame->context || !frame->context->has_pending_raise) {
            char diagnostic[256];
            char rhs_preview[128];
            size_t preview_len = 0;
            for (size_t preview = rhs_start; preview < stmt->token_end && preview_len + tokens->items[preview].len + 2 < sizeof(rhs_preview); preview++) {
                if (preview_len > 0) rhs_preview[preview_len++] = ' ';
                memcpy(rhs_preview + preview_len, tokens->items[preview].lexeme, tokens->items[preview].len);
                preview_len += tokens->items[preview].len;
            }
            rhs_preview[preview_len] = '\0';
            snprintf(diagnostic, sizeof(diagnostic), "assignment RHS evaluation failed at line %zu (rhs token %zu: %.100s)", stmt->line, rhs_start, rhs_preview);
            pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr(diagnostic)));
        }
        return -1;
    }
    if (!unpack_lhs && stmt->token_start + 2 < lhs_end &&
        tokens->items[stmt->token_start].kind == TY_TOKEN_IDENTIFIER &&
        tokens->items[stmt->token_start + 1].kind == TY_TOKEN_DOT &&
        tokens->items[stmt->token_start + 2].kind == TY_TOKEN_IDENTIFIER) {
        char obj_name[256];
        char attr_name[256];
        if (token_to_cstr(&tokens->items[stmt->token_start], obj_name, sizeof(obj_name)) != 0 ||
            token_to_cstr(&tokens->items[stmt->token_start + 2], attr_name, sizeof(attr_name)) != 0) {
            ty_value_free(&value);
            return -1;
        }
        TyValue *object = ty_frame_lookup(frame, obj_name);
        if (!object || object->kind != TY_VALUE_OBJECT) {
            ty_value_free(&value);
            return -1;
        }
        if (augmented_add || augmented_sub) {
            TyValue *old = ty_object_attr_get(object, attr_name);
            if (!old || old->kind != TY_VALUE_INT || value.kind != TY_VALUE_INT) {
                ty_value_free(&value);
                return -1;
            }
            value.as.i = augmented_add ? old->as.i + value.as.i : old->as.i - value.as.i;
        }
        return ty_object_attr_set(object, attr_name, value);
    }
    if (unpack_lhs) {
        if (value.kind != TY_VALUE_LIST) {
            ty_value_free(&value);
            return -1;
        }
        char names[16][256];
        size_t name_count = 0;
        long starred = -1;
        for (size_t i = stmt->token_start; i < lhs_end;) {
            bool is_star = false;
            if (tokens->items[i].kind == TY_TOKEN_STAR) {
                is_star = true;
                i++;
            }
            if (i >= lhs_end || tokens->items[i].kind != TY_TOKEN_IDENTIFIER || name_count >= 16 ||
                token_to_cstr(&tokens->items[i], names[name_count], sizeof(names[name_count])) != 0) {
                ty_value_free(&value);
                return -1;
            }
            if (is_star) starred = (long)name_count;
            name_count++;
            i++;
            if (i < lhs_end && tokens->items[i].kind == TY_TOKEN_COMMA) i++;
        }
        if (starred < 0 && value.as.list->len != name_count) {
            ty_value_free(&value);
            return -1;
        }
        if (starred >= 0 && value.as.list->len + 1 < name_count) {
            ty_value_free(&value);
            return -1;
        }
        size_t src = 0;
        for (size_t n = 0; n < name_count; n++) {
            if ((long)n == starred) {
                size_t tail_count = name_count - n - 1;
                size_t star_count = value.as.list->len - src - tail_count;
                TyValue rest = ty_list();
                for (size_t j = 0; j < star_count; j++) {
                    if (ty_list_append(&rest, ty_value_clone(&value.as.list->items[src + j])) != 0) {
                        ty_value_free(&rest);
                        ty_value_free(&value);
                        return -1;
                    }
                }
                src += star_count;
                if (ty_frame_set_local(frame, names[n], rest) != 0) {
                    ty_value_free(&value);
                    return -1;
                }
            } else {
                if (src >= value.as.list->len || ty_frame_set_local(frame, names[n], ty_value_clone(&value.as.list->items[src])) != 0) {
                    ty_value_free(&value);
                    return -1;
                }
                src++;
            }
        }
        ty_value_free(&value);
        return 0;
    }
    const TyToken *name = &tokens->items[stmt->token_start];
    char buf[256];
    if (name->len >= sizeof(buf)) {
        ty_value_free(&value);
        return -1;
    }
    memcpy(buf, name->lexeme, name->len);
    buf[name->len] = '\0';
    if (stmt->token_start + 1 < lhs_end && tokens->items[stmt->token_start + 1].kind == TY_TOKEN_LBRACKET) {
        size_t close = stmt->token_start + 2;
        size_t depth = 1;
        while (close < lhs_end && depth > 0) {
            if (tokens->items[close].kind == TY_TOKEN_LBRACKET) depth++;
            else if (tokens->items[close].kind == TY_TOKEN_RBRACKET) depth--;
            if (depth == 0) break;
            close++;
        }
        if (close >= lhs_end || tokens->items[close].kind != TY_TOKEN_RBRACKET) {
            ty_value_free(&value);
            return -1;
        }
        TyValue key = ty_none();
        if (eval_token_expr(tokens, stmt->token_start + 2, close, frame, &key) != 0) {
            ty_value_free(&value);
            return -1;
        }
        TyValue *base = ty_frame_lookup(frame, buf);
        if (!base) {
            ty_value_free(&key);
            ty_value_free(&value);
            return -1;
        }
        if (base->kind == TY_VALUE_DICT || base->kind == TY_VALUE_AST_RECORD) {
            TyString key_text = value_to_string(&key);
            ty_value_free(&key);
            if (augmented_add || augmented_sub) {
                TyValue *old = ty_dict_get(base, key_text.data ? key_text.data : "");
                if (!old || old->kind != TY_VALUE_INT || value.kind != TY_VALUE_INT) {
                    ty_string_free(&key_text);
                    ty_value_free(&value);
                    return -1;
                }
                value.as.i = augmented_add ? old->as.i + value.as.i : old->as.i - value.as.i;
            }
            if (!key_text.data || ty_dict_set(base, key_text.data, value) != 0) {
                ty_string_free(&key_text);
                return -1;
            }
            ty_string_free(&key_text);
            return 0;
        }
        if (base->kind == TY_VALUE_LIST && key.kind == TY_VALUE_INT &&
            normalize_index(key.as.i, base->as.list->len) >= 0 &&
            (size_t)normalize_index(key.as.i, base->as.list->len) < base->as.list->len) {
            if (ty_value_make_unique(base) != 0) {
                ty_value_free(&key);
                ty_value_free(&value);
                return -1;
            }
            int64_t list_idx = normalize_index(key.as.i, base->as.list->len);
            if (augmented_add || augmented_sub) {
                TyValue *old = &base->as.list->items[list_idx];
                if (old->kind != TY_VALUE_INT || value.kind != TY_VALUE_INT) {
                    ty_value_free(&key);
                    ty_value_free(&value);
                    return -1;
                }
                value.as.i = augmented_add ? old->as.i + value.as.i : old->as.i - value.as.i;
            }
            ty_value_free(&base->as.list->items[list_idx]);
            base->as.list->items[list_idx] = value;
            ty_value_free(&key);
            return 0;
        }
        /* The bootstrap compiler historically used range(n) as a compact
         * zero-filled mutable work array.  Keep that internal compatibility
         * while exposing range's descriptor/attribute surface: the first
         * indexed write materialises the range into an ordinary list, after
         * which the normal list assignment path above owns the mutation. */
        if (base->kind == TY_VALUE_RANGE && key.kind == TY_VALUE_INT) {
            int64_t range_len = 0;
            if (!range_value_length(base, &range_len) || range_len < 0) {
                ty_value_free(&key);
                ty_value_free(&value);
                return -1;
            }
            TyValue materialized = ty_list();
            for (int64_t range_idx = 0; range_idx < range_len; range_idx++) {
                TyValue item = ty_none();
                if (!range_value_at(base, range_idx, &item) || ty_list_append(&materialized, item) != 0) {
                    ty_value_free(&item);
                    ty_value_free(&materialized);
                    ty_value_free(&key);
                    ty_value_free(&value);
                    return -1;
                }
            }
            ty_value_free(base);
            *base = materialized;
            int64_t list_idx = normalize_index(key.as.i, base->as.list->len);
            if (list_idx < 0 || (size_t)list_idx >= base->as.list->len) {
                ty_value_free(&key);
                ty_value_free(&value);
                return -1;
            }
            ty_value_free(&base->as.list->items[list_idx]);
            base->as.list->items[list_idx] = value;
            ty_value_free(&key);
            return 0;
        }
        ty_value_free(&key);
        ty_value_free(&value);
        return -1;
    }
    if (augmented_floor) {
        TyValue *old = ty_frame_lookup(frame, buf);
        if (!old || !value_is_number(old) || !value_is_number(&value) || value_as_double(&value) == 0.0) { ty_value_free(&value); return -1; }
        double q = floor(value_as_double(old) / value_as_double(&value));
        bool result_float = old->kind == TY_VALUE_FLOAT || value.kind == TY_VALUE_FLOAT;
        ty_value_free(&value);
        value = result_float ? ty_float(q) : ty_int((int64_t)q);
    }
    if (augmented_pow) {
        TyValue *old = ty_frame_lookup(frame, buf);
        if (!old || !value_is_number(old) || !value_is_number(&value)) { ty_value_free(&value); return -1; }
        double result = pow(value_as_double(old), value_as_double(&value));
        bool result_float = old->kind == TY_VALUE_FLOAT || value.kind == TY_VALUE_FLOAT;
        ty_value_free(&value);
        value = result_float ? ty_float(result) : ty_int((int64_t)result);
    }
    if (augmented_union) {
        TyValue *old = ty_frame_lookup(frame, buf);
        if (old && old->kind == TY_VALUE_INT && value.kind == TY_VALUE_INT) {
            value.as.i = old->as.i | value.as.i;
        } else {
        if (!old || old->kind != TY_VALUE_DICT || value.kind != TY_VALUE_DICT) {
            ty_value_free(&value);
            return -1;
        }
        TyValue merged = ty_dict();
        for (size_t pass = 0; pass < 2; pass++) {
            TyValue *source = pass == 0 ? old : &value;
            for (size_t i = 0; i < source->as.dict->len; i++) {
                TyDictEntry *entry = &source->as.dict->items[i];
                if (ty_dict_set(&merged, entry->key.data, ty_value_clone(entry->value)) != 0) {
                    ty_value_free(&merged); ty_value_free(&value); return -1;
                }
            }
        }
        ty_value_free(&value);
        value = merged;
        }
    }
    if (augmented_amp || augmented_caret || augmented_lshift || augmented_rshift) {
        TyValue *old = ty_frame_lookup(frame, buf);
        if (!old || old->kind != TY_VALUE_INT || value.kind != TY_VALUE_INT) {
            ty_value_free(&value);
            return -1;
        }
        int64_t shift = value.as.i;
        if ((augmented_lshift || augmented_rshift) && (shift < 0 || shift >= 63)) {
            ty_value_free(&value);
            return -1;
        }
        if (augmented_amp) value.as.i = old->as.i & value.as.i;
        else if (augmented_caret) value.as.i = old->as.i ^ value.as.i;
        else if (augmented_lshift) value.as.i = old->as.i << shift;
        else value.as.i = old->as.i >> shift;
    }
    if (augmented_add || augmented_sub) {
        TyValue *old = ty_frame_lookup(frame, buf);
        if (!old || old->kind != TY_VALUE_INT || value.kind != TY_VALUE_INT) {
            ty_value_free(&value);
            return -1;
        }
        value.as.i = augmented_add ? old->as.i + value.as.i : old->as.i - value.as.i;
    }
    int bind_rc = ty_frame_set_local(frame, buf, value);
    if (bind_rc != 0) {
        pending_raise_set(frame->context, ty_string_value(ty_string_from_cstr("assignment environment bind failed")));
    }
    return bind_rc;
}

static TyExecResult execute_range(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, size_t start, size_t end, TyFrame *frame);

static TyExecResult execute_statement_body(
    const TyTokenList *tokens,
    const TyProgram *program,
    const TyStmtList *statements,
    const TyStmt *stmt,
    TyFrame *frame
) {
    if (stmt->body_statement_start > stmt->body_statement_end ||
        stmt->body_statement_end > statements->len) {
        return exec_signal(
            TY_EXEC_RAISE,
            ty_string_value(ty_string_from_cstr("invalid statement body range"))
        );
    }
    return execute_range(
        tokens,
        program,
        statements,
        stmt->body_statement_start,
        stmt->body_statement_end,
        frame
    );
}

static TyExecResult execute_if_chain(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, size_t *index, size_t end, TyFrame *frame) {
    size_t i = *index;
    while (i < end) {
        const TyStmt *stmt = &statements->items[i];
        if (stmt->kind != TY_STMT_IF && stmt->kind != TY_STMT_ELIF && stmt->kind != TY_STMT_ELSE) break;
        bool run = false;
        if (stmt->kind == TY_STMT_ELSE) {
            run = true;
        } else {
            size_t cond_start = stmt->token_start + 1;
            size_t cond_end = stmt->header_colon;
            TyValue cond = ty_none();
            if (eval_token_expr(tokens, cond_start, cond_end, frame, &cond) != 0) {
                TyValue raised = ty_none();
                if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
                char diagnostic[128];
                snprintf(diagnostic, sizeof(diagnostic), "condition eval failed at line %zu", stmt->line);
                return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr(diagnostic)));
            }
            run = ty_value_truthy(&cond);
            ty_value_free(&cond);
        }
        if (run) {
            TyExecResult result = execute_statement_body(tokens, program, statements, stmt, frame);
            size_t scan = i + 1;
            while (scan < end) {
                if (statements->items[scan].depth > stmt->depth) {
                    scan++;
                    continue;
                }
                if (statements->items[scan].depth == stmt->depth &&
                    (statements->items[scan].kind == TY_STMT_ELIF || statements->items[scan].kind == TY_STMT_ELSE)) {
                    scan++;
                    continue;
                }
                break;
            }
            *index = scan == 0 ? i : scan - 1;
            return result;
        }
        i++;
        while (i < end && statements->items[i].depth > stmt->depth) i++;
        if (i >= end || statements->items[i].depth != stmt->depth) break;
        if (statements->items[i].kind != TY_STMT_ELIF && statements->items[i].kind != TY_STMT_ELSE) break;
    }
    *index = i == 0 ? 0 : i - 1;
    return exec_ok();
}

static TyExecResult execute_try_chain(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, size_t *index, size_t end, TyFrame *frame) {
    size_t i = *index;
    const TyStmt *try_stmt = &statements->items[i];
    TyExecResult try_result = execute_statement_body(tokens, program, statements, try_stmt, frame);
    TyExecResult final_result = exec_ok();
    bool handled = try_result.signal != TY_EXEC_RAISE;
    size_t scan = i + 1;
    size_t last_chain = i;
    while (scan < end) {
        const TyStmt *stmt = &statements->items[scan];
        if (stmt->depth > try_stmt->depth) {
            scan++;
            continue;
        }
        if (stmt->depth != try_stmt->depth || (stmt->kind != TY_STMT_EXCEPT && stmt->kind != TY_STMT_FINALLY)) break;
        last_chain = scan;
        if (stmt->kind == TY_STMT_EXCEPT && !handled && try_result.signal == TY_EXEC_RAISE) {
            size_t as_pos = stmt->token_start + 1;
            while (as_pos < stmt->token_end && tokens->items[as_pos].kind != TY_TOKEN_KW_AS) as_pos++;
            if (as_pos + 1 < stmt->token_end && tokens->items[as_pos + 1].kind == TY_TOKEN_IDENTIFIER) {
                char err_name[256];
                if (token_to_cstr(&tokens->items[as_pos + 1], err_name, sizeof(err_name)) == 0) {
                    if (ty_frame_set_local(frame, err_name, ty_value_clone(&try_result.value)) != 0) {
                        ty_value_free(&try_result.value);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("except bind failed")));
                    }
                }
            }
            TyExecResult except_result = execute_statement_body(tokens, program, statements, stmt, frame);
            ty_value_free(&try_result.value);
            try_result = except_result;
            handled = try_result.signal != TY_EXEC_RAISE;
        } else if (stmt->kind == TY_STMT_FINALLY) {
            final_result = execute_statement_body(tokens, program, statements, stmt, frame);
        }
        scan++;
    }
    *index = last_chain;
    if (final_result.signal != TY_EXEC_OK) {
        if (try_result.signal != TY_EXEC_OK) ty_value_free(&try_result.value);
        return final_result;
    }
    return handled ? try_result : try_result;
}

static TyExecResult execute_while_stmt(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, const TyStmt *stmt, TyFrame *frame) {
    size_t cond_start = stmt->token_start + 1;
    size_t cond_end = stmt->header_colon;
    size_t guard = 0;
    /* Large self-hosting compiler generations legitimately execute many more
       interpreter-level loop iterations than ordinary programs.  Keep a
       finite runaway guard, but leave enough headroom for the compiler's
       fixed-point planning passes. */
    while (guard++ < 20000000) {
        TyValue cond = ty_none();
        if (eval_token_expr(tokens, cond_start, cond_end, frame, &cond) != 0) {
            TyValue raised = ty_none();
            if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
            char diagnostic[128];
            snprintf(diagnostic, sizeof(diagnostic), "while eval failed at line %zu", stmt->line);
            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr(diagnostic)));
        }
        bool run = ty_value_truthy(&cond);
        ty_value_free(&cond);
        if (!run) return exec_ok();
        TyExecResult result = execute_statement_body(tokens, program, statements, stmt, frame);
        if (result.signal == TY_EXEC_RETURN || result.signal == TY_EXEC_RAISE) return result;
        if (result.signal == TY_EXEC_BREAK) {
            ty_value_free(&result.value);
            return exec_ok();
        }
        if (result.signal == TY_EXEC_CONTINUE) ty_value_free(&result.value);
    }
    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("while iteration guard exceeded")));
}

static int token_to_cstr(const TyToken *token, char *out, size_t cap) {
    if (!token || !out || token->len + 1 > cap) return -1;
    memcpy(out, token->lexeme, token->len);
    out[token->len] = '\0';
    return 0;
}

static TyExecResult execute_for_stmt(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, const TyStmt *stmt, TyFrame *frame) {
    if (stmt->token_start + 3 >= stmt->token_end || tokens->items[stmt->token_start].kind != TY_TOKEN_KW_FOR ||
        tokens->items[stmt->token_start + 1].kind != TY_TOKEN_IDENTIFIER) {
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for header parse failed")));
    }
    char loop_names[4][256];
    size_t loop_name_count = 0;
    size_t in_pos = stmt->token_start + 2;
    while (in_pos < stmt->token_end && tokens->items[in_pos].kind != TY_TOKEN_KW_IN) in_pos++;
    if (in_pos >= stmt->token_end) return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for missing in")));
    size_t scan = stmt->token_start + 1;
    while (scan < in_pos) {
        if (tokens->items[scan].kind != TY_TOKEN_IDENTIFIER || loop_name_count >= 4 ||
            token_to_cstr(&tokens->items[scan], loop_names[loop_name_count], sizeof(loop_names[loop_name_count])) != 0) {
            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for variable parse failed")));
        }
        loop_name_count++;
        scan++;
        if (scan < in_pos && tokens->items[scan].kind == TY_TOKEN_COMMA) scan++;
    }
    if (loop_name_count == 0) return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for missing variable")));
    size_t expr_start = in_pos + 1;
    size_t expr_end = stmt->header_colon;
    TyValue iterable = ty_none();
    if (eval_token_expr(tokens, expr_start, expr_end, frame, &iterable) != 0) {
        TyValue raised = ty_none();
        if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for iterable eval failed")));
    }

    /* Materialise a range only at the bootstrap evaluator boundary.  This
     * keeps the existing list iteration/ownership machinery unchanged while
     * preserving the range descriptor and its attributes for user code. */
    if (range_value_is(&iterable)) {
        int64_t length = 0;
        if (!range_value_length(&iterable, &length) || length < 0) {
            ty_value_free(&iterable);
            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("range iteration failed")));
        }
        TyValue expanded = ty_list();
        for (int64_t i = 0; i < length; i++) {
            TyValue item = ty_none();
            if (!range_value_at(&iterable, i, &item) || ty_list_append(&expanded, item) != 0) {
                ty_value_free(&item); ty_value_free(&expanded); ty_value_free(&iterable);
                return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("range iteration failed")));
            }
        }
        ty_value_free(&iterable);
        iterable = expanded;
    }

    if (iterable.kind == TY_VALUE_LIST) {
        for (size_t i = 0; i < iterable.as.list->len; i++) {
            if (loop_name_count == 1) {
                if (frame_set_iteration_value(frame, loop_names[0], &iterable.as.list->items[i]) != 0) {
                    ty_value_free(&iterable);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for bind failed")));
                }
            } else {
                if (iterable.as.list->items[i].kind != TY_VALUE_LIST || iterable.as.list->items[i].as.list->len < loop_name_count) {
                    ty_value_free(&iterable);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for unpack failed")));
                }
                for (size_t b = 0; b < loop_name_count; b++) {
                    if (frame_set_iteration_value(frame, loop_names[b], &iterable.as.list->items[i].as.list->items[b]) != 0) {
                        ty_value_free(&iterable);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for bind failed")));
                    }
                }
            }
            TyExecResult result = execute_statement_body(tokens, program, statements, stmt, frame);
            if (result.signal == TY_EXEC_RETURN || result.signal == TY_EXEC_RAISE) {
                ty_value_free(&iterable);
                return result;
            }
            if (result.signal == TY_EXEC_BREAK) {
                ty_value_free(&result.value);
                ty_value_free(&iterable);
                return exec_ok();
            }
            if (result.signal == TY_EXEC_CONTINUE) ty_value_free(&result.value);
        }
    } else if (iterable.kind == TY_VALUE_STRING) {
        for (size_t i = 0; i < iterable.as.s->len; i++) {
            if (loop_name_count != 1 || ty_frame_set_local(frame, loop_names[0], ty_string_value(ty_string_copy(iterable.as.s->data + i, 1))) != 0) {
                ty_value_free(&iterable);
                return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for bind failed")));
            }
            TyExecResult result = execute_statement_body(tokens, program, statements, stmt, frame);
            if (result.signal == TY_EXEC_RETURN || result.signal == TY_EXEC_RAISE) {
                ty_value_free(&iterable);
                return result;
            }
            if (result.signal == TY_EXEC_BREAK) {
                ty_value_free(&result.value);
                ty_value_free(&iterable);
                return exec_ok();
            }
            if (result.signal == TY_EXEC_CONTINUE) ty_value_free(&result.value);
        }
    } else if (iterable.kind == TY_VALUE_DICT) {
        if (loop_name_count != 1) {
            ty_value_free(&iterable);
            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for dict unpack unsupported")));
        }
        for (size_t i = 0; i < iterable.as.dict->len; i++) {
            if (ty_frame_set_local(frame, loop_names[0], ty_string_value(ty_string_copy(iterable.as.dict->items[i].key.data, iterable.as.dict->items[i].key.len))) != 0) {
                ty_value_free(&iterable);
                return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for bind failed")));
            }
            TyExecResult result = execute_statement_body(tokens, program, statements, stmt, frame);
            if (result.signal == TY_EXEC_RETURN || result.signal == TY_EXEC_RAISE) {
                ty_value_free(&iterable);
                return result;
            }
            if (result.signal == TY_EXEC_BREAK) {
                ty_value_free(&result.value);
                ty_value_free(&iterable);
                return exec_ok();
            }
            if (result.signal == TY_EXEC_CONTINUE) ty_value_free(&result.value);
        }
    } else {
        ty_value_free(&iterable);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("for iterable unsupported")));
    }

    ty_value_free(&iterable);
    return exec_ok();
}

static TyExecResult execute_with_stmt(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, const TyStmt *stmt, TyFrame *frame) {
    size_t as_pos = stmt->token_start + 1;
    while (as_pos < stmt->token_end && tokens->items[as_pos].kind != TY_TOKEN_KW_AS) as_pos++;
    if (as_pos + 1 >= stmt->token_end || tokens->items[as_pos + 1].kind != TY_TOKEN_IDENTIFIER) {
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("with header parse failed")));
    }
    size_t expr_start = stmt->token_start + 1;
    TyValue resource = ty_none();
    if (eval_token_expr(tokens, expr_start, as_pos, frame, &resource) != 0) {
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("with resource eval failed")));
    }
    char as_name[256];
    if (token_to_cstr(&tokens->items[as_pos + 1], as_name, sizeof(as_name)) != 0) {
        ty_value_free(&resource);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("with bind failed")));
    }
    if (ty_frame_set_local(frame, as_name, resource) != 0) {
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("with bind failed")));
    }
    return execute_statement_body(tokens, program, statements, stmt, frame);
}

static int token_module_name(const TyTokenList *tokens, size_t start, size_t end, char *out, size_t cap) {
    size_t len = 0;
    for (size_t i = start; i < end;) {
        if (tokens->items[i].kind != TY_TOKEN_IDENTIFIER || len + tokens->items[i].len + 1u > cap) return -1;
        memcpy(out + len, tokens->items[i].lexeme, tokens->items[i].len);
        len += tokens->items[i].len;
        i++;
        if (i < end && tokens->items[i].kind == TY_TOKEN_DOT) {
            if (len + 2u > cap) return -1;
            out[len++] = '.';
            i++;
        } else {
            break;
        }
    }
    out[len] = '\0';
    return len == 0 ? -1 : 0;
}

static int dirname_copy(const char *path, char *out, size_t cap) {
    if (!path || !out || cap == 0) return -1;
    const char *slash = strrchr(path, '/');
    size_t len = slash ? (size_t)(slash - path) : 1u;
    if (!slash) {
        if (cap < 2) return -1;
        out[0] = '.';
        out[1] = '\0';
        return 0;
    }
    if (len == 0) len = 1;
    if (len + 1u > cap) return -1;
    memcpy(out, path, len);
    out[len] = '\0';
    return 0;
}

static void strip_last_path_component(char *path) {
    if (!path) return;
    char *slash = strrchr(path, '/');
    if (!slash) {
        strcpy(path, ".");
    } else if (slash == path) {
        slash[1] = '\0';
    } else {
        *slash = '\0';
    }
}

static int module_path_from_name(const char *current_path, const char *module_name, char *out, size_t cap) {
    if (!current_path || !module_name || !out || cap == 0) return -1;
    char root[1024];
    if (dirname_copy(current_path, root, sizeof(root)) != 0) return -1;
    char first[128];
    size_t first_len = 0;
    while (module_name[first_len] && module_name[first_len] != '.' && first_len + 1u < sizeof(first)) {
        first[first_len] = module_name[first_len];
        first_len++;
    }
    first[first_len] = '\0';
    const char *base = strrchr(root, '/');
    base = base ? base + 1 : root;
    if (first_len > 0 && strcmp(base, first) == 0) strip_last_path_component(root);
    size_t len = snprintf(out, cap, "%s/", root);
    if (len >= cap) return -1;
    for (const char *p = module_name; *p; p++) {
        if (len + 1u >= cap) return -1;
        out[len++] = *p == '.' ? '/' : *p;
    }
    if (len + 4u >= cap) return -1;
    memcpy(out + len, ".ty", 4);
    return 0;
}

static TyExecResult execute_file_into_frame(const char *path, TyFrame *frame) {
    TySource source;
    if (ty_source_read(path, &source) != 0) {
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("import source read failed")));
    }
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) {
        ty_source_free(&source);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("import lex failed")));
    }
    TyProgram program;
    if (ty_parse_program(&tokens, &program) != 0) {
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("import parse failed")));
    }
    TyStmtList statements;
    if (ty_parse_statement_list(&tokens, &program, &statements) != 0) {
        ty_program_free(&program);
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("import statement parse failed")));
    }
    TyStmtList top;
    memset(&top, 0, sizeof(top));
    for (size_t i = 0; i < statements.len; i++) {
        if (statements.items[i].function_index != SIZE_MAX) continue;
        TyStmt *items = (TyStmt *)realloc(top.items, (top.len + 1u) * sizeof(TyStmt));
        if (!items) {
            ty_stmt_list_free(&top);
            ty_stmt_list_free(&statements);
            ty_program_free(&program);
            ty_token_list_free(&tokens);
            ty_source_free(&source);
            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("import allocation failed")));
        }
        top.items = items;
        top.items[top.len++] = statements.items[i];
        top.cap = top.len;
    }
    TyEvalContext *context = frame ? frame->context : NULL;
    if (!context) {
        ty_stmt_list_free(&top);
        ty_stmt_list_free(&statements);
        ty_program_free(&program);
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("import evaluation context missing")));
    }
    const TyTokenList *old_tokens = context->tokens;
    const TyProgram *old_program = context->program;
    TyStmtList *old_statements = context->statements;
    const char *old_path = context->source_path;
    context->tokens = &tokens;
    context->program = &program;
    context->statements = &statements;
    context->source_path = path;
    TyExecResult result = top.len == 0 ? exec_ok() : execute_range(&tokens, &program, &top, 0, top.len, frame);
    context->tokens = old_tokens;
    context->program = old_program;
    context->statements = old_statements;
    context->source_path = old_path;
    ty_stmt_list_free(&top);
    ty_stmt_list_free(&statements);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return result;
}

static bool execute_metadata_stmt(const TyTokenList *tokens, const TyStmt *stmt, TyFrame *frame) {
    if (!tokens || !stmt || stmt->token_start >= stmt->token_end) return false;
    const TyToken *first = &tokens->items[stmt->token_start];
    if ((token_text_is(first, "module") || token_text_is(first, "export")) &&
        stmt->token_start + 1 < stmt->token_end &&
        tokens->items[stmt->token_start + 1].kind == TY_TOKEN_IDENTIFIER) {
        return true;
    }
    if (token_text_is(first, "from") &&
        stmt->token_start + 5 < stmt->token_end &&
        token_text_is(&tokens->items[stmt->token_start + 1], "selfhost") &&
        tokens->items[stmt->token_start + 2].kind == TY_TOKEN_DOT &&
        token_text_is(&tokens->items[stmt->token_start + 3], "std")) {
        return true;
    }
    if ((token_text_is(first, "import") || token_text_is(first, "from")) && frame && frame->context && frame->context->source_path) {
        size_t module_start = stmt->token_start + 1;
        size_t module_end = stmt->token_end;
        if (token_text_is(first, "from")) {
            module_end = module_start;
            while (module_end < stmt->token_end && !token_text_is(&tokens->items[module_end], "import")) module_end++;
        }
        char module_name[512];
        char module_path[2048];
        if (token_module_name(tokens, module_start, module_end, module_name, sizeof(module_name)) == 0 &&
            module_path_from_name(frame->context->source_path, module_name, module_path, sizeof(module_path)) == 0) {
            TyExecResult result = execute_file_into_frame(module_path, frame);
            if (result.signal == TY_EXEC_OK) {
                ty_value_free(&result.value);
                return true;
            }
            pending_raise_set(frame->context, result.value);
            return true;
        }
    }
    return false;
}

static TyExecResult execute_range(const TyTokenList *tokens, const TyProgram *program, const TyStmtList *statements, size_t start, size_t end, TyFrame *frame) {
    size_t base_depth = start < end ? statements->items[start].depth : 0;
    for (size_t i = start; i < end; i++) {
        const TyStmt *source_stmt = &statements->items[i];
        TyStmt guarded_stmt = *source_stmt;
        const TyStmt *stmt = &guarded_stmt;
        if (stmt->depth > base_depth) continue;
        if (execute_metadata_stmt(tokens, stmt, frame)) {
            TyValue raised = ty_none();
            if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
            continue;
        }
        if (stmt->kind != TY_STMT_IF && stmt->kind != TY_STMT_ELIF && stmt->kind != TY_STMT_ELSE &&
            stmt->kind != TY_STMT_WHILE && stmt->kind != TY_STMT_FOR && stmt->kind != TY_STMT_WITH &&
            stmt->kind != TY_STMT_TRY && stmt->kind != TY_STMT_EXCEPT && stmt->kind != TY_STMT_FINALLY) {
            size_t guard_pos = native_find_top_kind(tokens, stmt->token_start + 1, stmt->token_end, TY_TOKEN_KW_IF);
            size_t unless_pos = native_find_top_kind(tokens, stmt->token_start + 1, stmt->token_end, TY_TOKEN_KW_UNLESS);
            if (unless_pos < guard_pos) guard_pos = unless_pos;
            if (guard_pos < stmt->token_end) {
                TyValue condition = ty_none();
                if (eval_token_expr(tokens, guard_pos + 1, stmt->token_end, frame, &condition) != 0) {
                    TyValue raised = ty_none();
                    if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("statement guard evaluation failed")));
                }
                bool run_guarded = ty_value_truthy(&condition);
                ty_value_free(&condition);
                if (tokens->items[guard_pos].kind == TY_TOKEN_KW_UNLESS) run_guarded = !run_guarded;
                if (!run_guarded) continue;
                guarded_stmt.token_end = guard_pos;
            }
        }
        char error_buf[128];
        switch (stmt->kind) {
            case TY_STMT_ASSIGN:
                {
                    size_t eq = ty_tokens_assignment_eq(tokens, stmt->token_start, stmt->token_end);
                    TyExpr *lhs = NULL;
                    if (eq < stmt->token_end && ty_parse_expression_tokens(tokens, stmt->token_start, eq, &lhs) == 0 && lhs && lhs->kind == TY_EXPR_SLICE && lhs->left && lhs->left->kind == TY_EXPR_VAR) {
                        TyValue receiver = ty_none();
                        TyValue start = ty_none();
                        TyValue stop = ty_none();
                        TyValue replacement = ty_none();
                        if (ty_eval_expr(lhs->left, frame, &receiver) != 0 || (lhs->right && ty_eval_expr(lhs->right, frame, &start) != 0) || (lhs->children.len > 0 && ty_eval_expr(lhs->children.items[0], frame, &stop) != 0) || eval_token_expr(tokens, eq + 1, stmt->token_end, frame, &replacement) != 0 || receiver.kind != TY_VALUE_LIST || replacement.kind != TY_VALUE_LIST) {
                            ty_expr_free(lhs); ty_value_free(&receiver); ty_value_free(&start); ty_value_free(&stop); ty_value_free(&replacement);
                            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("slice assignment failed")));
                        }
                        if (!lhs->right) start = ty_none();
                        if (lhs->children.len == 0) stop = ty_none();
                        int64_t first = start.kind == TY_VALUE_NONE ? 0 : start.as.i;
                        int64_t last = stop.kind == TY_VALUE_NONE ? (int64_t)receiver.as.list->len : stop.as.i;
                        if (first < 0) first += (int64_t)receiver.as.list->len;
                        if (last < 0) last += (int64_t)receiver.as.list->len;
                        if (first < 0) first = 0;
                        if (last < 0) last = 0;
                        if (first > (int64_t)receiver.as.list->len) first = (int64_t)receiver.as.list->len;
                        if (last > (int64_t)receiver.as.list->len) last = (int64_t)receiver.as.list->len;
                        TyValue result = ty_list();
                        for (size_t item = 0; item < (size_t)first; item++) ty_list_append(&result, ty_value_clone(&receiver.as.list->items[item]));
                        for (size_t item = 0; item < replacement.as.list->len; item++) ty_list_append(&result, ty_value_clone(&replacement.as.list->items[item]));
                        for (size_t item = (size_t)last; item < receiver.as.list->len; item++) ty_list_append(&result, ty_value_clone(&receiver.as.list->items[item]));
                        int set_rc = ty_frame_set_local(frame, lhs->left->text.data, result);
                        ty_expr_free(lhs); ty_value_free(&receiver); ty_value_free(&start); ty_value_free(&stop); ty_value_free(&replacement);
                        if (set_rc != 0) return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("slice assignment failed")));
                        break;
                    }
                    ty_expr_free(lhs);
                }
                if (assign_simple_name(tokens, stmt, frame) != 0) {
                    TyValue raised = ty_none();
                    if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
                    snprintf(error_buf, sizeof(error_buf), "assign failed at line %zu name=%.*s", stmt->line,
                             (int)(stmt->token_end > stmt->token_start ?
                                   tokens->items[stmt->token_start].len : 0),
                             stmt->token_end > stmt->token_start ?
                                 tokens->items[stmt->token_start].lexeme : "");
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr(error_buf)));
                }
                break;
            case TY_STMT_EXPR: {
                TyValue ignored = ty_none();
                if (stmt->token_start + 1 == stmt->token_end &&
                    tokens->items[stmt->token_start].kind == TY_TOKEN_IDENTIFIER &&
                    token_text_is(&tokens->items[stmt->token_start], "pass")) {
                    break;
                }
                if (stmt->token_start < stmt->token_end && tokens->items[stmt->token_start].kind == TY_TOKEN_KW_DEL) {
                    TyExpr *target = NULL;
                    if (ty_parse_expression_tokens(tokens, stmt->token_start + 1, stmt->token_end, &target) != 0 || !target ||
                        (target->kind != TY_EXPR_INDEX && target->kind != TY_EXPR_SLICE) || !target->left || target->left->kind != TY_EXPR_VAR) {
                        ty_expr_free(target);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("delete requires a list item or slice target")));
                    }
                    TyValue values = ty_none();
                    TyValue first = ty_none();
                    TyValue stop_value = ty_none();
                    if (ty_eval_expr(target->left, frame, &values) != 0 ||
                        (target->right && ty_eval_expr(target->right, frame, &first) != 0) ||
                        (target->kind == TY_EXPR_SLICE && target->children.len > 0 && ty_eval_expr(target->children.items[0], frame, &stop_value) != 0)) {
                        ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("delete evaluation failed")));
                    }
                    if (target->kind == TY_EXPR_SLICE && !target->right) first = ty_none();
                    if (target->kind == TY_EXPR_SLICE && target->children.len == 0) stop_value = ty_none();
                    if (values.kind == TY_VALUE_DICT && target->kind == TY_EXPR_INDEX) {
                        if (first.kind != TY_VALUE_STRING) {
                            ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("KeyError: invalid dictionary key")));
                        }
                        TyValue result = ty_dict();
                        bool found = false;
                        for (size_t item = 0; item < values.as.dict->len; item++) {
                            TyDictEntry *entry = &values.as.dict->items[item];
                            if (entry->key.len == first.as.s->len && memcmp(entry->key.data, first.as.s->data, first.as.s->len) == 0) { found = true; continue; }
                            if (ty_dict_set(&result, entry->key.data, ty_value_clone(entry->value)) != 0) { ty_value_free(&result); ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("delete allocation failed"))); }
                        }
                        if (!found || ty_frame_set_local(frame, target->left->text.data, result) != 0) { ty_value_free(&result); ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("KeyError: key not found"))); }
                        ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value); break;
                    }
                    if (values.kind != TY_VALUE_LIST || (target->kind == TY_EXPR_INDEX && first.kind != TY_VALUE_INT) ||
                        (target->kind == TY_EXPR_SLICE && first.kind != TY_VALUE_INT && first.kind != TY_VALUE_NONE) ||
                        (target->kind == TY_EXPR_SLICE && stop_value.kind != TY_VALUE_INT && stop_value.kind != TY_VALUE_NONE)) {
                        ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("delete evaluation failed")));
                    }
                    int64_t start = first.kind == TY_VALUE_NONE ? 0 : first.as.i;
                    int64_t stop = (int64_t)values.as.list->len;
                    if (target->kind == TY_EXPR_INDEX) {
                        if (start < 0) start += (int64_t)values.as.list->len;
                        if (start < 0 || (size_t)start >= values.as.list->len) {
                            ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                            return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("IndexError: list index out of range")));
                        }
                        stop = start + 1;
                    } else {
                        if (stop_value.kind == TY_VALUE_INT) stop = stop_value.as.i;
                        if (start < 0) start += (int64_t)values.as.list->len;
                        if (stop < 0) stop += (int64_t)values.as.list->len;
                        if (start < 0) start = 0;
                        if (stop < 0) stop = 0;
                        if (start > (int64_t)values.as.list->len) start = (int64_t)values.as.list->len;
                        if (stop > (int64_t)values.as.list->len) stop = (int64_t)values.as.list->len;
                    }
                    TyValue result = ty_list();
                    for (size_t item = 0; item < values.as.list->len; item++) {
                        if ((int64_t)item < start || (int64_t)item >= stop) {
                            if (ty_list_append(&result, ty_value_clone(&values.as.list->items[item])) != 0) {
                                ty_value_free(&result); ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                                return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("delete allocation failed")));
                            }
                        }
                    }
                    if (ty_frame_set_local(frame, target->left->text.data, result) != 0) {
                        ty_value_free(&result); ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("delete assignment failed")));
                    }
                    ty_expr_free(target); ty_value_free(&values); ty_value_free(&first); ty_value_free(&stop_value);
                    break;
                }
                if (eval_token_expr(tokens, stmt->token_start, stmt->token_end, frame, &ignored) != 0) {
                    TyValue raised = ty_none();
                    if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
                    snprintf(error_buf, sizeof(error_buf), "expr failed at line %zu", stmt->line);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr(error_buf)));
                }
                ty_value_free(&ignored);
                break;
            }
            case TY_STMT_RETURN: {
                TyValue value = ty_none();
                if (stmt->token_start + 1 < stmt->token_end && eval_token_expr(tokens, stmt->token_start + 1, stmt->token_end, frame, &value) != 0) {
                    TyValue raised = ty_none();
                    if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
                    snprintf(error_buf, sizeof(error_buf), "return eval failed at line %zu", stmt->line);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr(error_buf)));
                }
                return exec_signal(TY_EXEC_RETURN, value);
            }
            case TY_STMT_RAISE: {
                TyValue value = ty_none();
                if (stmt->token_start + 1 < stmt->token_end) {
                    if (eval_token_expr(tokens, stmt->token_start + 1, stmt->token_end, frame, &value) != 0) value = ty_string_value(ty_string_from_cstr("raise"));
                }
                return exec_signal(TY_EXEC_RAISE, value);
            }
            case TY_STMT_YIELD: {
                TyValue value = ty_none();
                if (stmt->token_start + 1 < stmt->token_end && eval_token_expr(tokens, stmt->token_start + 1, stmt->token_end, frame, &value) != 0) {
                    TyValue raised = ty_none();
                    if (pending_raise_take(frame->context, &raised)) return exec_signal(TY_EXEC_RAISE, raised);
                    snprintf(error_buf, sizeof(error_buf), "yield eval failed at line %zu", stmt->line);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr(error_buf)));
                }
                TyValue *items = ty_frame_lookup(frame, "__yield_values");
                if (!items) {
                    if (ty_frame_set_local(frame, "__yield_values", ty_list()) != 0) {
                        ty_value_free(&value);
                        return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("yield init failed")));
                    }
                    items = ty_frame_lookup(frame, "__yield_values");
                }
                if (!items || items->kind != TY_VALUE_LIST || ty_list_append(items, value) != 0) {
                    ty_value_free(&value);
                    return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("yield append failed")));
                }
                break;
            }
            case TY_STMT_IF:
                {
                    TyExecResult result = execute_if_chain(tokens, program, statements, &i, end, frame);
                    if (result.signal != TY_EXEC_OK) return result;
                }
                break;
            case TY_STMT_ELIF:
            case TY_STMT_ELSE:
                break;
            case TY_STMT_TRY:
                {
                    TyExecResult result = execute_try_chain(tokens, program, statements, &i, end, frame);
                    if (result.signal != TY_EXEC_OK) return result;
                }
                break;
            case TY_STMT_EXCEPT:
            case TY_STMT_FINALLY:
                break;
            case TY_STMT_WHILE:
                {
                    TyExecResult result = execute_while_stmt(tokens, program, statements, stmt, frame);
                    if (result.signal != TY_EXEC_OK) return result;
                    size_t after_body = i + 1;
                    while (after_body < end && statements->items[after_body].depth > stmt->depth) after_body++;
                    if (after_body > 0) i = after_body - 1;
                }
                break;
            case TY_STMT_FOR:
                {
                    TyExecResult result = execute_for_stmt(tokens, program, statements, stmt, frame);
                    if (result.signal != TY_EXEC_OK) return result;
                    size_t after_body = i + 1;
                    while (after_body < end && statements->items[after_body].depth > stmt->depth) after_body++;
                    if (after_body > 0) i = after_body - 1;
                }
                break;
            case TY_STMT_WITH:
                {
                    TyExecResult result = execute_with_stmt(tokens, program, statements, stmt, frame);
                    if (result.signal != TY_EXEC_OK) return result;
                    size_t after_body = i + 1;
                    while (after_body < end && statements->items[after_body].depth > stmt->depth) after_body++;
                    if (after_body > 0) i = after_body - 1;
                }
                break;
            case TY_STMT_BREAK: return exec_signal(TY_EXEC_BREAK, ty_none());
            case TY_STMT_CONTINUE: return exec_signal(TY_EXEC_CONTINUE, ty_none());
            default:
                return exec_signal(TY_EXEC_RAISE, ty_string_value(ty_string_from_cstr("unsupported statement")));
        }
    }
    return exec_ok();
}

static int find_function_stmt_range(const TyProgram *program, const TyStmtList *statements, const TyFunction *fn, size_t *start, size_t *end) {
    ty_runtime_stats_note_function_range_lookup();
    size_t fn_index = (size_t)(fn - program->functions);
    if (fn_index >= statements->function_range_count || !statements->function_start || !statements->function_end) return -1;
    if (statements->function_start[fn_index] == SIZE_MAX || statements->function_end[fn_index] == SIZE_MAX) return -1;
    *start = statements->function_start[fn_index];
    *end = statements->function_end[fn_index];
    return *start <= *end && *end <= statements->len ? 0 : -1;
}

static int execute_function_with_bound_args(TyEvalContext *context, const char *name, TyValue *args, const bool *supplied, size_t argc, TyValue *out) {
    if (!context || !context->tokens || !context->program || !context->statements || !name || !out) {
        pending_eval_failure(context, "function-input", name, argc);
        return -1;
    }
    const TyTokenList *tokens = context->tokens;
    const TyProgram *program = context->program;
    TyStmtList *statements = context->statements;
    const TyFunction *fn = ty_program_find_function(program, name);
    if (!fn) {
        pending_eval_failure(context, "function-lookup", name, argc);
        return -1;
    }
    ty_runtime_stats_note_function_call();
    size_t start = 0;
    size_t end = 0;
    if (find_function_stmt_range(program, statements, fn, &start, &end) != 0) {
        pending_eval_failure(context, "function-statement-range", name, argc);
        return -1;
    }
    TyEnv globals;
    TyFrame frame;
    ty_env_init(&globals);
    ty_frame_init(&frame, &globals);
    frame.context = context;
    for (size_t i = 0; i < fn->param_count; i++) {
        char name_buf[256];
        if (fn->params[i].name.len + 1 > sizeof(name_buf)) {
            ty_frame_free(&frame);
            ty_env_free(&globals);
            pending_eval_failure(context, "function-parameter-name", name, i);
            return -1;
        }
        memcpy(name_buf, fn->params[i].name.data, fn->params[i].name.len);
        name_buf[fn->params[i].name.len] = '\0';
        if (fn->params[i].vararg) {
            TyValue collected = ty_list();
            for (size_t j = i; j < argc; j++) {
                if (ty_list_append(&collected, ty_value_clone(&args[j])) != 0) {
                    ty_value_free(&collected);
                    ty_frame_free(&frame);
                    ty_env_free(&globals);
                    pending_eval_failure(context, "function-vararg-bind", name, i);
                    return -1;
                }
            }
            if (ty_frame_set_local(&frame, name_buf, collected) != 0) {
                ty_value_free(&collected);
                ty_frame_free(&frame);
                ty_env_free(&globals);
                pending_eval_failure(context, "function-vararg-bind", name, i);
                return -1;
            }
            continue;
        }
        bool has_arg = supplied ? (i < argc && supplied[i]) : (i < argc);
        TyValue bound = ty_none();
        if (has_arg) {
            TyValue retained = ty_value_retain(&args[i]);
            if ((args[i].kind != TY_VALUE_NONE && retained.kind == TY_VALUE_NONE) ||
                ty_frame_set_local(&frame, name_buf, retained) != 0) {
                ty_frame_free(&frame);
                ty_env_free(&globals);
                pending_eval_failure(context, "function-argument-bind", name, i);
                return -1;
            }
            continue;
        } else if (fn->params[i].has_default) {
            if (eval_token_expr(tokens, fn->params[i].default_start, fn->params[i].default_end, &frame, &bound) != 0) {
                ty_frame_free(&frame);
                ty_env_free(&globals);
                pending_eval_failure(context, "function-default-evaluation", name, i);
                return -1;
            }
        }
        if (ty_frame_set_local(&frame, name_buf, bound) != 0) {
            ty_value_free(&bound);
            ty_frame_free(&frame);
            ty_env_free(&globals);
            pending_eval_failure(context, "function-default-bind", name, i);
            return -1;
        }
    }

    const char *old_function_name = context->function_name;
    context->function_name = name;

    TyExecResult result = execute_range(tokens, program, statements, start, end, &frame);

    context->function_name = old_function_name;

    if (result.signal == TY_EXEC_RETURN || result.signal == TY_EXEC_OK) {
        if (result.signal == TY_EXEC_RETURN) {
            *out = result.value;
        } else {
            const TyValue *yielded = ty_frame_lookup_const(&frame, "__yield_values");
            *out = yielded ? ty_value_clone(yielded) : ty_none();
        }
    } else {
        if (result.signal == TY_EXEC_RAISE) {
            pending_raise_set(context, ty_value_clone(&result.value));
        } else {
            pending_eval_failure(context, "function-body-control", name, (size_t)result.signal);
        }
        ty_value_free(&result.value);
        ty_frame_free(&frame);
        ty_env_free(&globals);
        return -1;
    }
    ty_frame_free(&frame);
    ty_env_free(&globals);
    return 0;
}

int ty_execute_function(const TyTokenList *tokens, const TyProgram *program, const char *name, TyValue *out) {
    clear_last_raise();
    if (!tokens || !program || !name || !out) return -1;
    TyStmtList statements;
    if (ty_parse_statement_list(tokens, program, &statements) != 0) return -1;
    TyEvalContext context = {
        .tokens = tokens,
        .program = program,
        .statements = &statements,
        .function_name = "<top-level>",
        .pending_raise = ty_none(),
    };
    int rc = execute_function_with_args(&context, name, NULL, 0, out);
    publish_context_raise(&context);
    ty_stmt_list_free(&statements);
    return rc;
}

int ty_execute_function_args(const TyTokenList *tokens, const TyProgram *program, const char *name, TyValue *args, size_t argc, TyValue *out) {
    clear_last_raise();
    if (!tokens || !program || !name || !out) return -1;
    TyStmtList statements;
    if (ty_parse_statement_list(tokens, program, &statements) != 0) return -1;
    TyEvalContext context = {
        .tokens = tokens,
        .program = program,
        .statements = &statements,
        .function_name = "<top-level>",
        .pending_raise = ty_none(),
    };
    int rc = execute_function_with_args(&context, name, args, argc, out);
    publish_context_raise(&context);
    ty_stmt_list_free(&statements);
    return rc;
}

int ty_execute_top_level(const TyTokenList *tokens, const TyProgram *program) {
    return ty_execute_top_level_path(tokens, program, NULL);
}

int ty_execute_top_level_path(const TyTokenList *tokens, const TyProgram *program, const char *path) {
    clear_last_raise();
    if (!tokens || !program) return -1;
    TyStmtList statements;
    if (ty_parse_statement_list(tokens, program, &statements) != 0) return -1;
    TyStmtList top_statements;
    memset(&top_statements, 0, sizeof(top_statements));
    for (size_t i = 0; i < statements.len; i++) {
        if (statements.items[i].function_index == SIZE_MAX) {
            TyStmt *items = (TyStmt *)realloc(top_statements.items, (top_statements.len + 1u) * sizeof(TyStmt));
            if (!items) {
                ty_stmt_list_free(&statements);
                ty_stmt_list_free(&top_statements);
                return -1;
            }
            top_statements.items = items;
            top_statements.items[top_statements.len++] = statements.items[i];
            top_statements.cap = top_statements.len;
        }
    }
    TyEnv globals;
    TyFrame frame;
    ty_env_init(&globals);
    ty_frame_init(&frame, &globals);
    TyEvalContext context = {
        .tokens = tokens,
        .program = program,
        .statements = &statements,
        .source_path = path,
        .function_name = "<top-level>",
        .pending_raise = ty_none(),
    };
    frame.context = &context;
    TyExecResult result = top_statements.len == 0 ? exec_ok() : execute_range(tokens, program, &top_statements, 0, top_statements.len, &frame);
    if (result.signal == TY_EXEC_RAISE) {
        TyString message = value_to_string(&result.value);
        if (message.data) {
            fprintf(stderr, "runtime error: %s\n", message.data);
            ty_string_free(&message);
        }
    }
    int rc = result.signal == TY_EXEC_OK ? 0 : -1;
    publish_context_raise(&context);
    ty_value_free(&result.value);
    ty_frame_free(&frame);
    ty_env_free(&globals);
    ty_stmt_list_free(&top_statements);
    ty_stmt_list_free(&statements);
    return rc;
}

int ty_stmt_eval_selftest(const char *path, int64_t expected) {
    TySource source;
    if (ty_source_read(path, &source) != 0) return 1;
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) {
        ty_source_free(&source);
        return 1;
    }
    TyProgram program;
    if (ty_parse_program(&tokens, &program) != 0) {
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return 1;
    }
    TyValue out = ty_none();
    int rc = ty_execute_function(&tokens, &program, "main", &out);
    int ok = rc == 0 && out.kind == TY_VALUE_INT && out.as.i == expected;
    ty_value_free(&out);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return ok ? 0 : 1;
}

int ty_eval_selftest(void) {
    TyEnv globals;
    TyFrame frame;
    ty_env_init(&globals);
    ty_frame_init(&frame, &globals);
    TyEvalContext context = {
        .function_name = "<eval-selftest>",
        .pending_raise = ty_none(),
    };
    frame.context = &context;
    int ok = 1;
    ty_frame_set_local(&frame, "x", ty_int(5));
    ty_frame_set_local(&frame, "name", ty_string_value(ty_string_from_cstr("ty")));

    TyValue out;
    if (eval_text(&frame, "x + 7", &out) != 0 || out.kind != TY_VALUE_INT || out.as.i != 12) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "\"hi \" + name", &out) != 0 || out.kind != TY_VALUE_STRING || strcmp(out.as.s->data, "hi ty") != 0) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "[1, 2, x][2]", &out) != 0 || out.kind != TY_VALUE_INT || out.as.i != 5) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "x > 2 and name == \"ty\"", &out) != 0 || out.kind != TY_VALUE_BOOL || !out.as.b) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "len([1, 2, 3])", &out) != 0 || out.kind != TY_VALUE_INT || out.as.i != 3) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "\"  z  \".strip()", &out) != 0 || out.kind != TY_VALUE_STRING || strcmp(out.as.s->data, "z") != 0) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "\"alpha||beta||\".split(\"||\")", &out) != 0 ||
        out.kind != TY_VALUE_LIST || out.as.list->len != 3 ||
        out.as.list->items[0].kind != TY_VALUE_STRING || strcmp(out.as.list->items[0].as.s->data, "alpha") != 0 ||
        out.as.list->items[1].kind != TY_VALUE_STRING || strcmp(out.as.list->items[1].as.s->data, "beta") != 0 ||
        out.as.list->items[2].kind != TY_VALUE_STRING || out.as.list->items[2].as.s->len != 0) ok = 0;
    ty_value_free(&out);
    if (eval_text(&frame, "1 in 2", &out) == 0 || !context.has_pending_raise) ok = 0;
    ty_value_free(&out);
    TyValue raised = ty_none();
    if (!pending_raise_take(&context, &raised) || raised.kind != TY_VALUE_STRING) ok = 0;
    ty_value_free(&raised);
    if (eval_text(&frame, "x + 1", &out) != 0 || out.kind != TY_VALUE_INT || out.as.i != 6 || context.has_pending_raise) ok = 0;
    ty_value_free(&out);

    ty_frame_free(&frame);
    ty_env_free(&globals);
    return ok ? 0 : 1;
}
