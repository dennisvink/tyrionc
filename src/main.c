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
#include <errno.h>

static void usage(const char *argv0) {
    fprintf(stderr, "Usage:\n");
    fprintf(stderr, "  %s --scan <file.ty>\n", argv0);
    fprintf(stderr, "  %s --token-summary <file.ty>\n", argv0);
    fprintf(stderr, "  %s --tokens <file.ty> [limit]\n", argv0);
    fprintf(stderr, "  %s --parse-summary <file.ty>\n", argv0);
    fprintf(stderr, "  %s --expr-summary <file.ty>\n", argv0);
    fprintf(stderr, "  %s --stmt-summary <file.ty>\n", argv0);
    fprintf(stderr, "  %s --stmt-nodes <file.ty>\n", argv0);
    fprintf(stderr, "  %s --module-graph <file.ty>\n", argv0);
    fprintf(stderr, "  %s --run <file.ty>\n", argv0);
    fprintf(stderr, "  %s --exec <file.ty> <function>\n", argv0);
    fprintf(stderr, "  %s --exec-call <file.ty> <function> [args...]\n", argv0);
    fprintf(stderr, "  %s --selfhost-cli <tyrionc.ty> [compiler-args...]\n", argv0);
    fprintf(stderr, "  %s --runtime-selftest\n", argv0);
    fprintf(stderr, "  %s --eval-selftest\n", argv0);
    fprintf(stderr, "  %s --stmt-eval-selftest <file.ty> [expected-int]\n", argv0);
    fprintf(stderr, "  %s --version\n", argv0);
}

static int read_source_or_report(const char *path, TySource *source) {
    char diagnostic[2048];
    if (ty_source_read_module_graph(path, source, diagnostic, sizeof(diagnostic)) != 0) {
        if (diagnostic[0] != '\0') fprintf(stderr, "%s\n", diagnostic);
        else perror(path);
        return 1;
    }
    return 0;
}

static int command_scan(const char *path) {
    TySource source;
    if (read_source_or_report(path, &source) != 0) return 1;
    TySourceInventory inventory = ty_source_inventory(&source);
    ty_source_inventory_print(&inventory, path);
    ty_source_free(&source);
    return 0;
}

static int command_tokens(const char *path, const char *limit_text, bool summary_only) {
    TySource source;
    if (read_source_or_report(path, &source) != 0) return 1;
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) {
        fprintf(stderr, "%s: lex failed\n", path);
        ty_source_free(&source);
        return 1;
    }
    TyTokenInventory inventory = ty_token_inventory(&tokens);
    ty_token_inventory_print(&inventory, path);
    if (!summary_only) {
        size_t limit = tokens.len;
        if (limit_text) {
            char *end = NULL;
            unsigned long parsed = strtoul(limit_text, &end, 10);
            if (end && *end == '\0') limit = (size_t)parsed;
        }
        if (limit > tokens.len) limit = tokens.len;
        for (size_t i = 0; i < limit; i++) {
            ty_token_print(&tokens.items[i]);
        }
    }
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return 0;
}

static int command_module_graph(const char *path) {
    TySource source;
    if (read_source_or_report(path, &source) != 0) return 1;
    const char *hash = strstr(source.text, "# module-graph-hash: ");
    size_t module_count = 0;
    const char *cursor = source.text;
    while ((cursor = strstr(cursor, "# module-source: ")) != NULL) {
        module_count++;
        cursor++;
    }
    if (!hash) {
        ty_source_free(&source);
        fprintf(stderr, "%s: module graph hash missing\n", path);
        return 1;
    }
    const char *hash_end = strchr(hash, '\n');
    size_t hash_len = hash_end ? (size_t)(hash_end - hash) : strlen(hash);
    printf("module_count=%zu source_bytes=%zu %.*s\n", module_count, source.len, (int)hash_len, hash);
    ty_source_free(&source);
    return 0;
}

static int command_parse_summary(const char *path) {
    TySource source;
    if (read_source_or_report(path, &source) != 0) return 1;
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) {
        fprintf(stderr, "%s: lex failed\n", path);
        ty_source_free(&source);
        return 1;
    }
    TyProgram program;
    if (ty_parse_program(&tokens, &program) != 0) {
        fprintf(stderr, "%s: parse failed\n", path);
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return 1;
    }
    ty_program_summary_print(&program, path);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return 0;
}

static int command_expr_summary(const char *path) {
    TySource source;
    if (read_source_or_report(path, &source) != 0) return 1;
    TyTokenList tokens;
    if (ty_lex_source(&source, &tokens) != 0) {
        fprintf(stderr, "%s: lex failed\n", path);
        ty_source_free(&source);
        return 1;
    }
    TyProgram program;
    if (ty_parse_program(&tokens, &program) != 0) {
        fprintf(stderr, "%s: parse failed\n", path);
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return 1;
    }
    TyExprInventory inventory = ty_expression_inventory(&tokens, &program);
    ty_expression_inventory_print(&inventory, path);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return inventory.parse_error_count == 0 ? 0 : 1;
}

static int load_tokens_and_program(const char *path, TySource *source, TyTokenList *tokens, TyProgram *program) {
    if (read_source_or_report(path, source) != 0) return 1;
    if (ty_lex_source(source, tokens) != 0) {
        fprintf(stderr, "%s: lex failed\n", path);
        ty_source_free(source);
        return 1;
    }
    if (ty_parse_program(tokens, program) != 0) {
        fprintf(stderr, "%s: parse failed\n", path);
        ty_token_list_free(tokens);
        ty_source_free(source);
        return 1;
    }
    return 0;
}

static int command_stmt_summary(const char *path) {
    TySource source;
    TyTokenList tokens;
    TyProgram program;
    if (load_tokens_and_program(path, &source, &tokens, &program) != 0) return 1;
    TyStmtInventory inventory = ty_statement_inventory(&tokens, &program);
    ty_statement_inventory_print(&inventory, path);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return inventory.unknown_count == 0 ? 0 : 1;
}

static int command_stmt_nodes(const char *path) {
    TySource source;
    TyTokenList tokens;
    TyProgram program;
    if (load_tokens_and_program(path, &source, &tokens, &program) != 0) return 1;
    TyStmtList statements;
    if (ty_parse_statement_list(&tokens, &program, &statements) != 0) {
        fprintf(stderr, "%s: statement parse failed\n", path);
        ty_program_free(&program);
        ty_token_list_free(&tokens);
        ty_source_free(&source);
        return 1;
    }
    ty_statement_list_summary_print(&statements, &program, path);
    ty_stmt_list_free(&statements);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return 0;
}

static int command_exec(const char *path, const char *function_name) {
    TySource source;
    TyTokenList tokens;
    TyProgram program;
    if (load_tokens_and_program(path, &source, &tokens, &program) != 0) return 1;
    TyValue out = ty_none();
    int rc = ty_execute_function(&tokens, &program, function_name, &out);
    if (rc != 0) {
        fprintf(stderr, "%s: execution failed for %s\n", path, function_name);
    } else if (out.kind == TY_VALUE_INT) {
        printf("return=%lld\n", (long long)out.as.i);
    } else if (out.kind == TY_VALUE_BOOL) {
        printf("return=%s\n", out.as.b ? "True" : "False");
    } else if (out.kind == TY_VALUE_STRING) {
        printf("return=%s\n", out.as.s->data ? out.as.s->data : "");
    } else if (out.kind != TY_VALUE_NONE) {
        printf("return=<value>\n");
    }
    ty_value_free(&out);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return rc == 0 ? 0 : 1;
}

static int command_run(const char *path) {
    TySource source;
    TyTokenList tokens;
    TyProgram program;
    if (load_tokens_and_program(path, &source, &tokens, &program) != 0) return 1;
    int rc = ty_execute_top_level_path(&tokens, &program, path);
    if (rc != 0) fprintf(stderr, "%s: top-level execution failed\n", path);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return rc == 0 ? 0 : 1;
}

static TyValue cli_arg_value(const char *text) {
    if (!text) return ty_none();
    if (strcmp(text, "True") == 0 || strcmp(text, "true") == 0) return ty_bool(true);
    if (strcmp(text, "False") == 0 || strcmp(text, "false") == 0) return ty_bool(false);
    if (strcmp(text, "None") == 0 || strcmp(text, "none") == 0) return ty_none();
    char *end = NULL;
    errno = 0;
    long long parsed = strtoll(text, &end, 10);
    if (errno == 0 && end && *end == '\0' && end != text) return ty_int((int64_t)parsed);
    return ty_string_value(ty_string_from_cstr(text));
}

static void print_return_value(const TyValue *out) {
    if (out->kind == TY_VALUE_INT) {
        printf("return=%lld\n", (long long)out->as.i);
    } else if (out->kind == TY_VALUE_BOOL) {
        printf("return=%s\n", out->as.b ? "True" : "False");
    } else if (out->kind == TY_VALUE_STRING) {
        printf("return=%s\n", out->as.s->data ? out->as.s->data : "");
    } else if (out->kind != TY_VALUE_NONE) {
        printf("return=<value>\n");
    }
}

static int command_exec_call(int argc, char **argv) {
    const char *path = argv[2];
    const char *function_name = argv[3];
    size_t arg_count = (size_t)(argc - 4);
    TyValue *args = NULL;
    if (arg_count > 0) {
        args = (TyValue *)calloc(arg_count, sizeof(TyValue));
        if (!args) return 1;
        for (size_t i = 0; i < arg_count; i++) args[i] = cli_arg_value(argv[4 + (int)i]);
    }

    TySource source;
    TyTokenList tokens;
    TyProgram program;
    if (load_tokens_and_program(path, &source, &tokens, &program) != 0) {
        for (size_t i = 0; i < arg_count; i++) ty_value_free(&args[i]);
        free(args);
        return 1;
    }
    TyValue out = ty_none();
    int rc = ty_execute_function_args(&tokens, &program, function_name, args, arg_count, &out);
    if (rc != 0) {
        char raised[1024];
        if (ty_take_pending_raise_text(raised, sizeof(raised)) && raised[0] != '\0') {
            fprintf(stderr, "%s: execution failed for %s: %s\n", path, function_name, raised);
        } else {
            fprintf(stderr, "%s: execution failed for %s\n", path, function_name);
        }
    } else {
        print_return_value(&out);
    }
    ty_value_free(&out);
    for (size_t i = 0; i < arg_count; i++) ty_value_free(&args[i]);
    free(args);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return rc == 0 ? 0 : 1;
}

static int command_selfhost_cli(int argc, char **argv) {
    const char *path = argv[2];
    TySource source;
    TyTokenList tokens;
    TyProgram program;
    if (load_tokens_and_program(path, &source, &tokens, &program) != 0) return 1;

    TyValue list = ty_list();
    for (int i = 3; i < argc; i++) {
        if (ty_list_append(&list, ty_string_value(ty_string_from_cstr(argv[i]))) != 0) {
            ty_value_free(&list);
            ty_program_free(&program);
            ty_token_list_free(&tokens);
            ty_source_free(&source);
            return 1;
        }
    }
    TyValue args[1];
    args[0] = list;
    TyValue out = ty_none();
    int rc = ty_execute_function_args(&tokens, &program, "cli_main", args, 1, &out);
    if (rc != 0) {
        char raised[1024];
        if (ty_take_pending_raise_text(raised, sizeof(raised)) && raised[0] != '\0') {
            fprintf(stderr, "%s: selfhost cli execution failed: %s\n", path, raised);
        } else {
            fprintf(stderr, "%s: selfhost cli execution failed\n", path);
        }
    }
    ty_value_free(&out);
    ty_value_free(&args[0]);
    ty_program_free(&program);
    ty_token_list_free(&tokens);
    ty_source_free(&source);
    return rc == 0 ? 0 : 1;
}

int main(int argc, char **argv) {
    ty_runtime_stats_init();
    if (argc == 2 && (strcmp(argv[1], "--version") == 0 || strcmp(argv[1], "-V") == 0)) {
        puts("tyrionc 1.0.0");
        return 0;
    }
    if (argc == 2 && strcmp(argv[1], "--runtime-selftest") == 0) {
        int rc = ty_runtime_selftest();
        puts(rc == 0 ? "runtime_selftest=ok" : "runtime_selftest=fail");
        return rc;
    }
    if (argc == 2 && strcmp(argv[1], "--eval-selftest") == 0) {
        int rc = ty_eval_selftest();
        puts(rc == 0 ? "eval_selftest=ok" : "eval_selftest=fail");
        return rc;
    }
    if ((argc == 3 || argc == 4) && strcmp(argv[1], "--stmt-eval-selftest") == 0) {
        int64_t expected = 15;
        if (argc == 4) {
            char *end = NULL;
            errno = 0;
            long long parsed = strtoll(argv[3], &end, 10);
            if (errno != 0 || !end || *end != '\0') {
                fprintf(stderr, "invalid expected integer: %s\n", argv[3]);
                return 2;
            }
            expected = (int64_t)parsed;
        }
        int rc = ty_stmt_eval_selftest(argv[2], expected);
        puts(rc == 0 ? "stmt_eval_selftest=ok" : "stmt_eval_selftest=fail");
        return rc;
    }
    if (argc == 3 && strcmp(argv[1], "--scan") == 0) {
        return command_scan(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--token-summary") == 0) {
        return command_tokens(argv[2], NULL, true);
    }
    if ((argc == 3 || argc == 4) && strcmp(argv[1], "--tokens") == 0) {
        return command_tokens(argv[2], argc == 4 ? argv[3] : NULL, false);
    }
    if (argc == 3 && strcmp(argv[1], "--parse-summary") == 0) {
        return command_parse_summary(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--expr-summary") == 0) {
        return command_expr_summary(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--stmt-summary") == 0) {
        return command_stmt_summary(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--stmt-nodes") == 0) {
        return command_stmt_nodes(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--module-graph") == 0) {
        return command_module_graph(argv[2]);
    }
    if (argc == 4 && strcmp(argv[1], "--exec") == 0) {
        return command_exec(argv[2], argv[3]);
    }
    if (argc == 3 && strcmp(argv[1], "--run") == 0) {
        return command_run(argv[2]);
    }
    if (argc >= 4 && strcmp(argv[1], "--exec-call") == 0) {
        return command_exec_call(argc, argv);
    }
    if (argc >= 3 && strcmp(argv[1], "--selfhost-cli") == 0) {
        return command_selfhost_cli(argc, argv);
    }
    usage(argc > 0 ? argv[0] : "tyrionc");
    return 2;
}
