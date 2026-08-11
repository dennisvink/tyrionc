/*
 * Tyrion Bootstrap Compiler
 * (c) 2026 Dennis Vink — https://drvink.com/
 * Project: https://github.com/dennisvink/
 * SPDX-License-Identifier: MIT
 */

#include "tyrionc.h"

#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef const char *(*TyExtCallFn)(const char *op, const char *payload);
typedef const char *(*TyExtUnaryFn)(const char *payload);

struct TyExtHandle {
    size_t refcount;
    void *dl;
    TyExtCallFn call;
    TyExtUnaryFn unary;
};

static char *candidate_library_name(const char *path_or_name) {
    if (!path_or_name || path_or_name[0] == '\0') return NULL;
    if (strchr(path_or_name, '/') || strstr(path_or_name, ".dylib") || strstr(path_or_name, ".so")) {
        return strdup(path_or_name);
    }
#if defined(__APPLE__)
    const char *prefix = "libtyrion_";
    const char *suffix = ".dylib";
#else
    const char *prefix = "libtyrion_";
    const char *suffix = ".so";
#endif
    size_t len = strlen(prefix) + strlen(path_or_name) + strlen(suffix) + 1u;
    char *out = (char *)malloc(len);
    if (!out) return NULL;
    snprintf(out, len, "%s%s%s", prefix, path_or_name, suffix);
    return out;
}

static char *candidate_call_symbol_name(const char *path_or_name) {
    if (!path_or_name || path_or_name[0] == '\0') return NULL;
    if (strchr(path_or_name, '/') || strstr(path_or_name, ".dylib") || strstr(path_or_name, ".so")) {
        return NULL;
    }
    const char *prefix = "tyext_";
    const char *suffix = "_call_v1";
    size_t len = strlen(prefix) + strlen(path_or_name) + strlen(suffix) + 1u;
    char *out = (char *)malloc(len);
    if (!out) return NULL;
    snprintf(out, len, "%s%s%s", prefix, path_or_name, suffix);
    return out;
}

static TyExtHandle *load_handle_with_symbol(const char *path_or_name, const char *symbol, int call_signature) {
    char *candidate = candidate_library_name(path_or_name);
    if (!candidate) return NULL;
    void *dl = dlopen(candidate, RTLD_NOW | RTLD_LOCAL);
    free(candidate);
    if (!dl) return NULL;
    const char *name = symbol && symbol[0] != '\0' ? symbol : "tyrion_ext_call";
    void *fn = dlsym(dl, name);
    if (!fn) {
        dlclose(dl);
        return NULL;
    }
    TyExtHandle *handle = (TyExtHandle *)calloc(1, sizeof(*handle));
    if (!handle) {
        dlclose(dl);
        return NULL;
    }
    handle->refcount = 1;
    handle->dl = dl;
    if (call_signature) {
        handle->call = (TyExtCallFn)fn;
    } else {
        handle->unary = (TyExtUnaryFn)fn;
    }
    return handle;
}

TyExtHandle *ty_ext_load(const char *path_or_name) {
    char *call_symbol = candidate_call_symbol_name(path_or_name);
    if (call_symbol) {
        TyExtHandle *handle = load_handle_with_symbol(path_or_name, call_symbol, 1);
        free(call_symbol);
        if (handle) return handle;
    }
    return load_handle_with_symbol(path_or_name, "tyrion_ext_call", 1);
}

TyExtHandle *ty_ext_load_symbol(const char *path_or_name, const char *symbol) {
    const char *name = symbol && symbol[0] != '\0' ? symbol : "tyrion_ext_call";
    return load_handle_with_symbol(path_or_name, name, strcmp(name, "tyrion_ext_call") == 0);
}

TyExtHandle *ty_ext_retain(TyExtHandle *handle) {
    if (handle) handle->refcount++;
    return handle;
}

char *ty_ext_call(TyExtHandle *handle, const char *op, const char *payload) {
    if (!handle) return NULL;
    const char *out = NULL;
    if (handle->call) out = handle->call(op ? op : "", payload ? payload : "");
    else if (handle->unary) out = handle->unary(payload ? payload : "");
    return out ? strdup(out) : NULL;
}

int ty_ext_unload(TyExtHandle *handle) {
    if (!handle) return 0;
    if (handle->refcount > 1) {
        handle->refcount--;
        return 1;
    }
    int ok = 1;
    if (handle->dl) ok = dlclose(handle->dl) == 0;
    free(handle);
    return ok;
}
