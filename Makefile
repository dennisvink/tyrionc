CC ?= cc
CFLAGS ?= -std=c11 -Wall -Wextra -Werror -O2 -g
CPPFLAGS ?= -Iinclude -D_POSIX_C_SOURCE=200809L -D_XOPEN_SOURCE=700
LDFLAGS ?=
LDLIBS ?= -ldl -lm

BIN ?= build/tyrionc
SRCS := \
	src/main.c \
	src/source.c \
	src/runtime.c \
	src/eval.c \
	src/parser.c \
	src/lexer.c \
	src/ext_abi.c
OBJS := $(SRCS:src/%.c=build/%.o)

.PHONY: all clean test test-cache

all: $(BIN)

test: $(BIN)
	./$(BIN) --runtime-selftest
	./$(BIN) --eval-selftest
	sh ./tests/test_evaluator_ownership.sh

test-cache: $(BIN)
	bash ./tests/test_module_graph_cache.sh
	bash ./tests/test_ast_cache.sh

$(BIN): $(OBJS)
	@mkdir -p $(@D)
	$(CC) $(LDFLAGS) -o $@ $(OBJS) $(LDLIBS)

build/%.o: src/%.c include/tyrionc.h
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -c $< -o $@

clean:
	rm -rf build
