/*
 * Tyrion Bootstrap Compiler
 * (c) 2026 Dennis Vink — https://drvink.com/
 * Project: https://github.com/dennisvink/
 * SPDX-License-Identifier: MIT
 */

#ifndef TYRIONC_H
#define TYRIONC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct TyString {
    char *data;
    size_t len;
} TyString;

typedef struct TyValueString {
    size_t refcount;
    char *data;
    size_t len;
} TyValueString;

typedef enum TyValueKind {
    TY_VALUE_NONE = 0,
    TY_VALUE_BOOL,
    TY_VALUE_INT,
    TY_VALUE_FLOAT,
    TY_VALUE_STRING,
    TY_VALUE_LIST,
    TY_VALUE_RANGE,
    TY_VALUE_DICT,
    TY_VALUE_FILE,
    TY_VALUE_LAMBDA,
    TY_VALUE_OBJECT,
    TY_VALUE_EXT,
    TY_VALUE_WRITER,
    TY_VALUE_TOKEN_RECORD,
    TY_VALUE_AST_RECORD,
    TY_VALUE_AST_BUILDER
} TyValueKind;

typedef struct TyValue TyValue;
typedef struct TyExpr TyExpr;
typedef struct TyObject TyObject;
typedef struct TyExtHandle TyExtHandle;
typedef struct TyWriter TyWriter;
typedef struct TyAstBuilder TyAstBuilder;

typedef struct TyList {
    size_t refcount;
    TyValue *items;
    size_t len;
    size_t cap;
} TyList;

typedef struct TyDictEntry {
    TyString key;
    TyValue *value;
} TyDictEntry;

typedef struct TyDict {
    size_t refcount;
    TyDictEntry *items;
    size_t len;
    size_t cap;
    /* Optional open-addressed lookup index. `items` remains the canonical
     * insertion-ordered representation used by iteration and cache encoding. */
    size_t *index_slots;
    size_t index_cap;
} TyDict;

typedef struct TyFileStream {
    void *handle;
    size_t refcount;
} TyFileStream;

typedef struct TyFileValue {
    TyString path;
    TyString mode;
    size_t offset;
    TyFileStream *stream;
} TyFileValue;

typedef struct TyTokenRecordValue {
    TyString kind;
    TyString text;
    int64_t line;
    int64_t column;
} TyTokenRecordValue;

struct TyValue {
    TyValueKind kind;
    union {
        bool b;
        int64_t i;
        double f;
        TyValueString *s;
        TyList *list;
        struct {
            int64_t start;
            int64_t stop;
            int64_t step;
        } range;
        TyDict *dict;
        TyFileValue file;
        struct {
            TyString param;
            TyExpr *body;
        } lambda;
        TyObject *object;
        TyExtHandle *ext;
        TyWriter *writer;
        TyAstBuilder *ast_builder;
        TyTokenRecordValue token;
    } as;
};

struct TyObject {
    size_t refcount;
    TyString class_name;
    TyValue attrs;
};

typedef struct TySource {
    char *path;
    char *text;
    size_t len;
} TySource;

typedef struct TySourceInventory {
    size_t line_count;
    size_t nonempty_line_count;
    size_t top_level_function_count;
    size_t native_helper_reference_count;
    size_t native_link_reference_count;
    size_t host_extension_reference_count;
    bool has_cli_main;
    bool has_selfhost_native_build;
} TySourceInventory;


typedef enum TyTokenKind {
    TY_TOKEN_EOF = 0,
    TY_TOKEN_NEWLINE,
    TY_TOKEN_INDENT,
    TY_TOKEN_DEDENT,
    TY_TOKEN_IDENTIFIER,
    TY_TOKEN_INT,
    TY_TOKEN_FLOAT,
    TY_TOKEN_STRING,
    TY_TOKEN_LPAREN,
    TY_TOKEN_RPAREN,
    TY_TOKEN_LBRACE,
    TY_TOKEN_RBRACE,
    TY_TOKEN_LBRACKET,
    TY_TOKEN_RBRACKET,
    TY_TOKEN_COMMA,
    TY_TOKEN_COLON,
    TY_TOKEN_DOT,
    TY_TOKEN_PLUS,
    TY_TOKEN_MINUS,
    TY_TOKEN_STAR,
    TY_TOKEN_SLASH,
    TY_TOKEN_FLOOR,
    TY_TOKEN_PERCENT,
    TY_TOKEN_PLUSEQ,
    TY_TOKEN_FLOOREQ,
    TY_TOKEN_PIPE,
    TY_TOKEN_PIPEEQ,
    TY_TOKEN_EQ,
    TY_TOKEN_EQEQ,
    TY_TOKEN_NE,
    TY_TOKEN_LT,
    TY_TOKEN_LE,
    TY_TOKEN_GT,
    TY_TOKEN_GE,
    TY_TOKEN_KW_DEF,
    TY_TOKEN_KW_DEL,
    TY_TOKEN_KW_CLASS,
    TY_TOKEN_KW_IF,
    TY_TOKEN_KW_ELIF,
    TY_TOKEN_KW_ELSE,
    TY_TOKEN_KW_WHILE,
    TY_TOKEN_KW_FOR,
    TY_TOKEN_KW_IN,
    TY_TOKEN_KW_RETURN,
    TY_TOKEN_KW_RAISE,
    TY_TOKEN_KW_TRY,
    TY_TOKEN_KW_EXCEPT,
    TY_TOKEN_KW_FINALLY,
    TY_TOKEN_KW_WITH,
    TY_TOKEN_KW_AS,
    TY_TOKEN_KW_AND,
    TY_TOKEN_KW_OR,
    TY_TOKEN_KW_NOT,
    TY_TOKEN_KW_TRUE,
    TY_TOKEN_KW_FALSE,
    TY_TOKEN_KW_NONE,
    TY_TOKEN_KW_BREAK,
    TY_TOKEN_KW_CONTINUE,
    TY_TOKEN_KW_UNLESS,
    TY_TOKEN_KW_LAMBDA,
    TY_TOKEN_KW_YIELD,
    TY_TOKEN_POW,
    TY_TOKEN_POWEQ,
    TY_TOKEN_AMP,
    TY_TOKEN_CARET,
    TY_TOKEN_TILDE,
    TY_TOKEN_LSHIFT,
    TY_TOKEN_RSHIFT,
    TY_TOKEN_AMPEQ,
    TY_TOKEN_CARETEQ,
    TY_TOKEN_LSHIFTEQ,
    TY_TOKEN_RSHIFTEQ,
    TY_TOKEN_UNKNOWN
} TyTokenKind;

typedef struct TyToken {
    TyTokenKind kind;
    const char *lexeme;
    size_t len;
    size_t line;
    size_t column;
} TyToken;

typedef struct TyTokenList {
    TyToken *items;
    size_t len;
    size_t cap;
} TyTokenList;

typedef struct TyTokenInventory {
    size_t token_count;
    size_t identifier_count;
    size_t keyword_count;
    size_t string_count;
    size_t int_count;
    size_t indent_count;
    size_t dedent_count;
    size_t unknown_count;
} TyTokenInventory;

typedef enum TyStmtKind {
    TY_STMT_UNKNOWN = 0,
    TY_STMT_FUNCTION,
    TY_STMT_ASSIGN,
    TY_STMT_EXPR,
    TY_STMT_RETURN,
    TY_STMT_RAISE,
    TY_STMT_IF,
    TY_STMT_ELIF,
    TY_STMT_ELSE,
    TY_STMT_WHILE,
    TY_STMT_FOR,
    TY_STMT_WITH,
    TY_STMT_CLASS,
    TY_STMT_TRY,
    TY_STMT_EXCEPT,
    TY_STMT_FINALLY,
    TY_STMT_YIELD,
    TY_STMT_BREAK,
    TY_STMT_CONTINUE
} TyStmtKind;

typedef enum TyExprKind {
    TY_EXPR_UNKNOWN = 0,
    TY_EXPR_NONE,
    TY_EXPR_BOOL,
    TY_EXPR_INT,
    TY_EXPR_FLOAT,
    TY_EXPR_STRING,
    TY_EXPR_VAR,
    TY_EXPR_KWARG,
    TY_EXPR_STARRED,
    TY_EXPR_LAMBDA,
    TY_EXPR_CALL,
    TY_EXPR_METHOD_CALL,
    TY_EXPR_ATTR,
    TY_EXPR_INDEX,
    TY_EXPR_SLICE,
    TY_EXPR_BINARY,
    TY_EXPR_UNARY,
    TY_EXPR_LIST,
    TY_EXPR_TUPLE,
    TY_EXPR_SET,
    TY_EXPR_DICT,
    TY_EXPR_LIST_COMP,
    TY_EXPR_DICT_COMP
} TyExprKind;

typedef struct TyParam {
    TyString name;
    bool vararg;
    bool has_default;
    size_t default_start;
    size_t default_end;
} TyParam;

typedef struct TyExprList {
    TyExpr **items;
    size_t len;
    size_t cap;
} TyExprList;

struct TyExpr {
    TyExprKind kind;
    TyString text;
    TyTokenKind op;
    int64_t int_value;
    double float_value;
    bool bool_value;
    TyExpr *left;
    TyExpr *right;
    TyExprList children;
};

typedef struct TyExprInventory {
    size_t expression_count;
    size_t literal_count;
    size_t variable_count;
    size_t call_count;
    size_t method_call_count;
    size_t index_count;
    size_t list_count;
    size_t dict_count;
    size_t binary_count;
    size_t unary_count;
    size_t parse_error_count;
} TyExprInventory;

typedef struct TyStmtInventory {
    size_t statement_count;
    size_t assign_count;
    size_t expr_count;
    size_t return_count;
    size_t raise_count;
    size_t if_count;
    size_t elif_count;
    size_t else_count;
    size_t while_count;
    size_t for_count;
    size_t with_count;
    size_t class_count;
    size_t break_count;
    size_t continue_count;
    size_t unknown_count;
    size_t max_block_depth;
} TyStmtInventory;

typedef struct TyBlock {
    size_t token_start;
    size_t token_end;
} TyBlock;

typedef struct TyStmt {
    TyStmtKind kind;
    size_t function_index;
    size_t token_start;
    size_t token_end;
    /* Header statements are executed repeatedly by the bootstrap evaluator.
       Cache their already-parsed top-level colon rather than rescanning token
       ranges on every loop/branch iteration. */
    size_t header_colon;
    TyBlock body;
    size_t body_statement_start;
    size_t body_statement_end;
    size_t depth;
    size_t line;
    size_t column;
} TyStmt;

typedef struct TyParsedExprEntry {
    size_t start;
    size_t end;
    TyExpr *expr;
    bool occupied;
} TyParsedExprEntry;

typedef struct TyStmtList {
    TyStmt *items;
    size_t len;
    size_t cap;
    size_t *function_start;
    size_t *function_end;
    size_t function_range_count;
    TyParsedExprEntry *expression_cache;
    size_t expression_cache_len;
    size_t expression_cache_cap;
} TyStmtList;

typedef enum TyExecSignal {
    TY_EXEC_OK = 0,
    TY_EXEC_RETURN,
    TY_EXEC_RAISE,
    TY_EXEC_BREAK,
    TY_EXEC_CONTINUE
} TyExecSignal;

typedef struct TyExecResult {
    TyExecSignal signal;
    TyValue value;
} TyExecResult;

typedef struct TyFunction {
    TyString name;
    TyParam *params;
    size_t param_count;
    size_t param_cap;
    TyBlock body;
    size_t line;
    size_t column;
} TyFunction;

typedef struct TyClass {
    TyString name;
    TyBlock body;
    size_t line;
    size_t column;
} TyClass;

typedef struct TyFunctionIndexEntry {
    uint64_t hash;
    size_t function_index;
    bool occupied;
} TyFunctionIndexEntry;

typedef struct TyProgram {
    TyFunction *functions;
    size_t function_count;
    size_t function_cap;
    TyClass *classes;
    size_t class_count;
    size_t class_cap;
    size_t top_level_stmt_count;
    TyFunctionIndexEntry *function_index;
    size_t function_index_capacity;
} TyProgram;

typedef struct TyBinding {
    TyString name;
    TyValue value;
} TyBinding;

typedef struct TyEnv {
    TyBinding *items;
    size_t len;
    size_t cap;
    /* Ordered bindings remain the semantic source of truth.  The index is an
     * internal accelerator for the bootstrap evaluator's repeated variable
     * lookups and may be rebuilt or omitted on allocation failure. */
    size_t *index_slots;
    size_t index_cap;
} TyEnv;

typedef struct TyEvalContext {
    const TyTokenList *tokens;
    const TyProgram *program;
    TyStmtList *statements;
    const char *source_path;
    const char *function_name;
    bool has_pending_raise;
    TyValue pending_raise;
} TyEvalContext;

typedef struct TyFrame {
    TyEnv locals;
    TyEnv *globals;
    TyEvalContext *context;
} TyFrame;

TyString ty_string_copy(const char *data, size_t len);
TyString ty_string_from_cstr(const char *data);
void ty_string_free(TyString *s);
int ty_cache_encode_value(const TyValue *value, TyString *out);
int ty_cache_decode_value(const TyString *text, TyValue *out);
bool ty_string_contains(TyString haystack, TyString needle);
bool ty_string_starts_with(TyString value, TyString prefix);
bool ty_string_ends_with(TyString value, TyString suffix);
TyString ty_string_strip(TyString value);
void ty_runtime_stats_init(void);
void ty_runtime_stats_note_function_lookup(size_t probes);
void ty_runtime_stats_note_function_call(void);
void ty_runtime_stats_note_function_range_lookup(void);
void ty_runtime_stats_note_value_clone(TyValueKind kind, size_t string_bytes);
void ty_runtime_stats_note_string_growth(size_t bytes_moved);

TyValue ty_none(void);
TyValue ty_bool(bool value);
TyValue ty_int(int64_t value);
TyValue ty_float(double value);
TyValue ty_string_value(TyString value);
TyValue ty_list(void);
TyValue ty_range(int64_t start, int64_t stop, int64_t step);
TyValue ty_dict(void);
TyValue ty_ast_record(void);
bool ty_ast_kind_known(const char *kind, size_t len);
bool ty_ast_field_allowed(const TyValue *record, const char *field);
TyValue ty_file_value(TyString path, TyString mode);
TyValue ty_object_value(TyString class_name);
TyValue ty_writer_open(TyString path);
TyValue ty_writer_open_memory(void);
int ty_writer_append(TyValue *writer, TyString text);
int ty_writer_close(TyValue *writer);
size_t ty_writer_bytes(const TyValue *writer);
TyString ty_writer_text(const TyValue *writer);
int ty_writer_set_x86_backend(TyValue *writer, bool enabled);
bool ty_writer_is_x86_backend(const TyValue *writer);
bool ty_writer_failed(const TyValue *writer);
int ty_writer_chunks(const TyValue *writer, size_t chunk_size, TyValue *out);
TyValue ty_value_clone(const TyValue *value);
TyValue ty_value_retain(const TyValue *value);
int ty_value_make_unique(TyValue *value);
TyValue ty_ast_builder_value(void);
int64_t ty_ast_builder_len(const TyValue *value, int64_t lane);
int ty_ast_builder_append(TyValue *value, int64_t lane, TyValue *item);
TyValue ty_ast_builder_get(const TyValue *value, int64_t lane, int64_t index);
TyValue ty_ast_builder_finish(TyValue *value);
int64_t ty_ast_builder_token_count(const TyValue *value);
int ty_ast_builder_token_append(
    TyValue *value,
    const TyValue *kind,
    const TyValue *text,
    int64_t line,
    int64_t column
);
TyValue ty_ast_builder_token_field(
    const TyValue *value,
    int64_t index,
    const char *field
);
void ty_value_init(TyValue *value);
int ty_value_copy(TyValue *dst, const TyValue *src);
int ty_value_move(TyValue *dst, TyValue *src);
void ty_value_release(TyValue *value);
void ty_value_free(TyValue *value);
bool ty_value_truthy(const TyValue *value);
int ty_list_append(TyValue *list, TyValue item);
int ty_list_remove_at(TyValue *list, size_t idx, TyValue *removed);
int ty_dict_set(TyValue *dict, const char *key, TyValue value);
TyValue *ty_dict_get(TyValue *dict, const char *key);
const TyValue *ty_dict_get_const(const TyValue *dict, const char *key);
int ty_object_attr_set(TyValue *object, const char *name, TyValue value);
TyValue *ty_object_attr_get(TyValue *object, const char *name);
const TyValue *ty_object_attr_get_const(const TyValue *object, const char *name);

void ty_env_init(TyEnv *env);
void ty_env_free(TyEnv *env);
int ty_env_set(TyEnv *env, const char *name, TyValue value);
TyValue *ty_env_get(TyEnv *env, const char *name);
const TyValue *ty_env_get_const(const TyEnv *env, const char *name);
void ty_frame_init(TyFrame *frame, TyEnv *globals);
void ty_frame_free(TyFrame *frame);
int ty_frame_set_local(TyFrame *frame, const char *name, TyValue value);
int ty_frame_set_global(TyFrame *frame, const char *name, TyValue value);
TyValue *ty_frame_lookup(TyFrame *frame, const char *name);
const TyValue *ty_frame_lookup_const(const TyFrame *frame, const char *name);
int ty_runtime_selftest(void);
int ty_eval_expr(const TyExpr *expr, TyFrame *frame, TyValue *out);
int ty_eval_selftest(void);
int ty_execute_function(const TyTokenList *tokens, const TyProgram *program, const char *name, TyValue *out);
int ty_execute_function_args(const TyTokenList *tokens, const TyProgram *program, const char *name, TyValue *args, size_t argc, TyValue *out);
int ty_execute_top_level(const TyTokenList *tokens, const TyProgram *program);
int ty_execute_top_level_path(const TyTokenList *tokens, const TyProgram *program, const char *path);
int ty_stmt_eval_selftest(const char *path, int64_t expected);
bool ty_take_pending_raise_text(char *out, size_t cap);

int ty_source_read(const char *path, TySource *out);
int ty_source_read_module_graph(const char *path, TySource *out, char *diagnostic, size_t diagnostic_cap);
void ty_source_free(TySource *source);
TySourceInventory ty_source_inventory(const TySource *source);
void ty_source_inventory_print(const TySourceInventory *inventory, const char *path);

int ty_lex_source(const TySource *source, TyTokenList *out);
void ty_token_list_free(TyTokenList *tokens);
const char *ty_token_kind_name(TyTokenKind kind);
void ty_token_print(const TyToken *token);
TyTokenInventory ty_token_inventory(const TyTokenList *tokens);
void ty_token_inventory_print(const TyTokenInventory *inventory, const char *path);

int ty_parse_program(const TyTokenList *tokens, TyProgram *out);
void ty_program_free(TyProgram *program);
void ty_program_summary_print(const TyProgram *program, const char *path);
const TyFunction *ty_program_find_function(const TyProgram *program, const char *name);
const TyClass *ty_program_find_class(const TyProgram *program, const char *name);
TyExprInventory ty_expression_inventory(const TyTokenList *tokens, const TyProgram *program);
void ty_expression_inventory_print(const TyExprInventory *inventory, const char *path);
int ty_parse_expression_tokens(const TyTokenList *tokens, size_t start, size_t end, TyExpr **out);
int ty_parse_expression_text(const char *text, TyExpr **out);
TyExpr *ty_expr_clone(const TyExpr *expr);
void ty_expr_free(TyExpr *expr);
size_t ty_tokens_line_end(const TyTokenList *tokens, size_t start, size_t end);
size_t ty_tokens_header_colon(const TyTokenList *tokens, size_t start, size_t end);
size_t ty_tokens_assignment_eq(const TyTokenList *tokens, size_t start, size_t end);
int ty_parse_statement_list(const TyTokenList *tokens, const TyProgram *program, TyStmtList *out);
int ty_statement_expression_cached(const TyTokenList *tokens, TyStmtList *statements, size_t start, size_t end, const TyExpr **out);
void ty_stmt_list_free(TyStmtList *statements);
TyStmtInventory ty_statement_inventory(const TyTokenList *tokens, const TyProgram *program);
void ty_statement_inventory_print(const TyStmtInventory *inventory, const char *path);
void ty_statement_list_summary_print(const TyStmtList *statements, const TyProgram *program, const char *path);

TyExtHandle *ty_ext_load(const char *path_or_name);
TyExtHandle *ty_ext_load_symbol(const char *path_or_name, const char *symbol);
TyExtHandle *ty_ext_retain(TyExtHandle *handle);
char *ty_ext_call(TyExtHandle *handle, const char *op, const char *payload);
int ty_ext_unload(TyExtHandle *handle);

#endif
