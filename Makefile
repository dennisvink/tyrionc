CC ?= cc
CFLAGS ?= -std=c11 -Wall -Wextra -Werror -O2 -g
CPPFLAGS ?= -Iinclude -D_POSIX_C_SOURCE=200809L -D_XOPEN_SOURCE=700
LDFLAGS ?=
LDLIBS ?= -ldl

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

.PHONY: all clean

all: $(BIN)

$(BIN): $(OBJS)
	@mkdir -p $(@D)
	$(CC) $(LDFLAGS) -o $@ $(OBJS) $(LDLIBS)

build/%.o: src/%.c include/tyrionc.h
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -c $< -o $@

clean:
	rm -rf build
