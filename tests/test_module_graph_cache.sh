#!/bin/sh
set -eu

root_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cache_dir=$(mktemp -d "${TMPDIR:-/tmp}/tyrion-module-graph-cache.XXXXXX")
trap 'rm -rf "$cache_dir"' EXIT HUP INT TERM

run_graph() {
    context=$1
    output=$2
    diagnostics=$3
    TYRION_MODULE_GRAPH_CACHE_DIR="$cache_dir" \
    TYRION_MODULE_GRAPH_CACHE_CONTEXT="$context" \
    TYRION_MODULE_GRAPH_CACHE_STATS=1 \
        "$root_dir/build/tyrionc" --module-graph "$root_dir/tyrionc.ty" \
        >"$output" 2>"$diagnostics"
}

run_graph 'compiler=1.0.0,target=x86_64,abi=1' "$cache_dir/first.graph" "$cache_dir/first.err"
grep -F 'module-graph-cache miss ' "$cache_dir/first.err" >/dev/null

run_graph 'compiler=1.0.0,target=x86_64,abi=1' "$cache_dir/second.graph" "$cache_dir/second.err"
grep -F 'module-graph-cache hit ' "$cache_dir/second.err" >/dev/null
cmp "$cache_dir/first.graph" "$cache_dir/second.graph"

run_graph 'compiler=1.0.0,target=aarch64,abi=1' "$cache_dir/target.graph" "$cache_dir/target.err"
grep -F 'module-graph-cache miss ' "$cache_dir/target.err" >/dev/null

run_graph 'compiler=1.0.1,target=x86_64,abi=1' "$cache_dir/version.graph" "$cache_dir/version.err"
grep -F 'module-graph-cache miss ' "$cache_dir/version.err" >/dev/null

run_graph 'compiler=1.0.0,target=x86_64,abi=2' "$cache_dir/abi.graph" "$cache_dir/abi.err"
grep -F 'module-graph-cache miss ' "$cache_dir/abi.err" >/dev/null

cache_count=0
for cache_file in "$cache_dir"/*.cache; do
    test -f "$cache_file"
    printf 'corrupt\n' >"$cache_file"
    cache_count=$((cache_count + 1))
done
test "$cache_count" -gt 0
run_graph 'compiler=1.0.0,target=x86_64,abi=1' "$cache_dir/recovered.graph" "$cache_dir/recovered.err"
grep -F 'module-graph-cache miss ' "$cache_dir/recovered.err" >/dev/null
cmp "$cache_dir/first.graph" "$cache_dir/recovered.graph"

if find "$cache_dir" -name '*.tmp.*' -print -quit | grep -q .; then
    echo 'module graph cache left an incomplete temporary entry' >&2
    exit 1
fi

echo 'module graph cache: cold, warm, target/version/ABI invalidation, corruption recovery, deterministic output, and atomic publication passed'
