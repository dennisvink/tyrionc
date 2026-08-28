#!/usr/bin/env bash
set -euo pipefail

root_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
fixture="$root_dir/../tyrion/compiler/tests/gap_range_methods_edge.ty"
cache_dir=$(mktemp -d "${TMPDIR:-/tmp}/tyrion-ast-cache.XXXXXX")
cleanup() {
    if [ "${TYRION_KEEP_TEST_WORK:-0}" = 1 ]; then
        echo "AST cache test work directory retained: $cache_dir" >&2
        return
    fi
    rm -rf "$cache_dir"
}
trap cleanup EXIT HUP INT TERM
function_unit_cache=false
if test "$(uname -s)" = Linux && test "$(uname -m)" = x86_64; then
    function_unit_cache=true
fi

cache_inode() {
    if test "$(uname -s)" = Darwin; then
        stat -f '%i' "$1"
    else
        stat -c '%i' "$1"
    fi
}

# Parsed-unit identities must reject every compatibility-axis change before a
# native build can observe stale frontend state. Exercise the cache API
# directly so target/version/ABI invalidation does not require cross-linking a
# second target merely to prove key separation.
context_cache_dir="$cache_dir/context"
mkdir "$context_cache_dir"
run_parse_context() {
    context=$1
    diagnostics=$2
    TYRION_AST_CACHE_STATS=1 \
        "$root_dir/build/tyrionc" --exec-call "$root_dir/../tyrion/tyrionc.ty" \
        parse_module_units "$fixture" "$context_cache_dir" "$context" \
        >/dev/null 2>"$diagnostics"
}
run_parse_context 'compiler=1.0.0,target=x86_64,abi=1,options=off' "$cache_dir/context-cold.err"
grep -F 'ast-cache encode' "$cache_dir/context-cold.err" >/dev/null
context_inode_snapshot="$cache_dir/context-inodes"
context_ast_count=0
for ast_file in "$context_cache_dir"/*.ast; do
    test -f "$ast_file"
    printf '%s %s\n' "${ast_file##*/}" "$(cache_inode "$ast_file")" >>"$context_inode_snapshot"
    context_ast_count=$((context_ast_count + 1))
done
test "$context_ast_count" -gt 0
run_parse_context 'compiler=1.0.0,target=x86_64,abi=1,options=off' "$cache_dir/context-warm.err"
grep -F 'ast-cache decode' "$cache_dir/context-warm.err" >/dev/null
# Function/interface fingerprints now use the same native cache codec as AST
# records, so its generic encoder diagnostic no longer proves an AST write.
# Parsed AST publication is atomic rename; an unchanged inode is the direct
# proof that the warm context run decoded rather than regenerated every unit.
while read -r ast_name ast_inode; do
    test "$(cache_inode "$context_cache_dir/$ast_name")" = "$ast_inode"
done <"$context_inode_snapshot"
run_parse_context 'compiler=1.0.0,target=aarch64,abi=1,options=off' "$cache_dir/context-target.err"
grep -F 'ast-cache encode' "$cache_dir/context-target.err" >/dev/null
run_parse_context 'compiler=1.0.1,target=x86_64,abi=1,options=off' "$cache_dir/context-version.err"
grep -F 'ast-cache encode' "$cache_dir/context-version.err" >/dev/null
run_parse_context 'compiler=1.0.0,target=x86_64,abi=2,options=off' "$cache_dir/context-abi.err"
grep -F 'ast-cache encode' "$cache_dir/context-abi.err" >/dev/null

run_build() {
    output=$1
    diagnostics=$2
    static_mode=$3
    source_fixture=$fixture
    if test "$#" -ge 4; then
        source_fixture=$4
    fi
    TYRION_AST_CACHE_STATS=1 \
        "$root_dir/build/tyrionc" --selfhost-cli "$root_dir/../tyrion/tyrionc.ty" \
        --build "$source_fixture" --out "$output" --cache-dir "$cache_dir" \
        --cache-stats \
        "--ext-static=$static_mode" --ext-dynamic=allowed --ext-dir "$root_dir/../tyrion/extensions" \
        >/dev/null 2>"$diagnostics"
}

artifact="$cache_dir/artifact"
TIMEFORMAT='%R'
{ time run_build "$artifact" "$cache_dir/cold.err" off; } 2>"$cache_dir/cold.time"
grep -F 'ast-cache encode' "$cache_dir/cold.err" >/dev/null
grep -F 'miss' "$cache_dir/.generated-asm-cache-events" >/dev/null
grep -F 'graph-miss' "$cache_dir/.module-graph-cache-events" >/dev/null
graph_cache=$(find "$cache_dir" -name '*.graphcache' -print -quit)
test -n "$graph_cache"
if $function_unit_cache; then
    test "$(grep -c -F 'unit-miss' "$cache_dir/.generated-asm-cache-events" || true)" -gt 0
    test "$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)" -gt 0
    cold_unit_cache=$(find "$cache_dir" -name '*.unitcache' -print -quit)
    cold_lowering_cache=$(find "$cache_dir" -name '*.lowercache' -print -quit)
    test -n "$cold_unit_cache"
    test -n "$cold_lowering_cache"
fi
# Both current object lanes cache relocatable root/callable objects rather
# than a legacy whole-program `.asmcache`. Linux x86 calls its final mode
# `sharded-object-link`; the shared AArch64 backend calls it
# `asm-object-link`, but has the same independently validated object cache
# contract. Detect that contract from the emitted artifact rather than a
# target-specific link-mode spelling.
object_cache_lane=false
# AArch64's callable-object manifest retains the original
# function-object-shard-count spelling. The x86 module-shard lane compacts
# those callable inputs and deliberately publishes object-shard-count instead.
# Both contracts carry independently cached relocatable objects, so accept
# either target-specific inventory field here.
if grep -Eq '^(function-object-shard-count|object-shard-count)=[1-9][0-9]*$' "$artifact.tyn"; then
    object_cache_lane=true
fi
if $object_cache_lane; then
    asm_cache=$(find "$cache_dir" -name '*.objectcache.o' -print -quit)
    reusable_cache_events="$cache_dir/.generated-object-cache-events"
else
    asm_cache=$(find "$cache_dir" -name '*.asmcache' -print -quit)
    reusable_cache_events="$cache_dir/.generated-asm-cache-events"
fi
test -n "$asm_cache"
cp "$asm_cache" "$cache_dir/asmcache.cold"
ast_snapshot_dir=""
if $object_cache_lane; then
    ast_snapshot_dir="$cache_dir/ast-cold"
    mkdir "$ast_snapshot_dir"
    for ast_file in "$cache_dir"/*.ast; do
        test -f "$ast_file"
        cp "$ast_file" "$ast_snapshot_dir/${ast_file##*/}"
    done
fi
ast_inode_snapshot="$cache_dir/ast-cold.inodes"
ast_cache_count=0
for ast_file in "$cache_dir"/*.ast; do
    test -f "$ast_file"
    printf '%s %s\n' "${ast_file##*/}" "$(cache_inode "$ast_file")" >>"$ast_inode_snapshot"
    ast_cache_count=$((ast_cache_count + 1))
done
test "$ast_cache_count" -gt 0
cp "$artifact" "$cache_dir/artifact.cold"
artifact_asm="$artifact.s"
if test ! -f "$artifact_asm"; then
    artifact_asm="$artifact.runtime.s"
fi
test -f "$artifact_asm"
cp "$artifact_asm" "$cache_dir/artifact.cold.s"

{ time run_build "$artifact" "$cache_dir/warm.err" off; } 2>"$cache_dir/warm.time"
grep -F 'ast-cache decode' "$cache_dir/warm.err" >/dev/null
grep -F 'graph-hit' "$cache_dir/.module-graph-cache-events" >/dev/null
if $object_cache_lane; then
    # The object lane can encode a root/object cache record during a warm
    # build. Compare the actual frontend records, not the shared primitive's
    # generic diagnostic, so this remains a precise AST-reuse assertion.
    for ast_file in "$cache_dir"/*.ast; do
        test -f "$ast_snapshot_dir/${ast_file##*/}"
        cmp "$ast_snapshot_dir/${ast_file##*/}" "$ast_file"
    done
    for ast_file in "$ast_snapshot_dir"/*.ast; do
        test -f "$cache_dir/${ast_file##*/}"
    done
fi
# Fingerprint records and AST records share the native cache encoder. The
# generic encoder trace can therefore occur on a true AST-cache hit. Each AST
# publication is an atomic rename, so unchanged inodes prove the warm build
# did not regenerate a parsed module.
while read -r ast_name ast_inode; do
    test "$(cache_inode "$cache_dir/$ast_name")" = "$ast_inode"
done <"$ast_inode_snapshot"
cmp "$cache_dir/asmcache.cold" "$asm_cache"
cmp "$cache_dir/artifact.cold.s" "$artifact_asm"
cmp "$cache_dir/artifact.cold" "$artifact"
grep -F 'hit' "$reusable_cache_events" >/dev/null

"$cache_dir/artifact.cold" >"$cache_dir/cold.run"
"$artifact" >"$cache_dir/warm.run"
cmp "$cache_dir/cold.run" "$cache_dir/warm.run"

# Compiler options are part of the cache context.  Changing the static
# extension policy must therefore produce misses rather than silently reusing
# the previous AST records.
run_build "$cache_dir/options" "$cache_dir/options.err" auto
grep -F 'ast-cache encode' "$cache_dir/options.err" >/dev/null

ast_cache_count=0
for cache_file in "$cache_dir"/*.ast; do
    test -f "$cache_file"
    printf 'corrupt\n' >"$cache_file"
    ast_cache_count=$((ast_cache_count + 1))
done
test "$ast_cache_count" -gt 0
printf 'corrupt\n' >"$asm_cache"
printf 'corrupt\n' >"$graph_cache"
unit_hits_before=$(grep -c -F 'unit-hit' "$cache_dir/.generated-asm-cache-events" || true)
run_build "$cache_dir/recovered" "$cache_dir/recovered.err" off
grep -F 'ast-cache encode' "$cache_dir/recovered.err" >/dev/null
if $object_cache_lane; then
    test -s "$asm_cache"
else
    head -n 1 "$asm_cache" | grep -F 'TYRION_GENERATED_ASM_CACHE_V1' >/dev/null
fi
head -n 1 "$graph_cache" | grep -F 'TYRION_AST_CACHE_V1' >/dev/null
unit_hits_after=$(grep -c -F 'unit-hit' "$cache_dir/.generated-asm-cache-events" || true)
if $function_unit_cache; then
    test "$unit_hits_after" -gt "$unit_hits_before"
fi

# Deleting one reusable generated unit must regenerate exactly that unit while
# retaining the other valid fragments. Force a whole-assembly miss so the
# unit cache is consulted again.
if $function_unit_cache; then
    rm -f "$cold_unit_cache"
    printf 'corrupt\n' >"$asm_cache"
    deleted_misses_before=$(grep -c -F 'unit-miss' "$cache_dir/.generated-asm-cache-events" || true)
    deleted_hits_before=$(grep -c -F 'unit-hit' "$cache_dir/.generated-asm-cache-events" || true)
    run_build "$cache_dir/deleted-recovered" "$cache_dir/deleted-recovered.err" off
    deleted_misses_after=$(grep -c -F 'unit-miss' "$cache_dir/.generated-asm-cache-events" || true)
    deleted_hits_after=$(grep -c -F 'unit-hit' "$cache_dir/.generated-asm-cache-events" || true)
    test $((deleted_misses_after - deleted_misses_before)) -eq 1
    test "$deleted_hits_after" -gt "$deleted_hits_before"
fi

# Lowering units are independent of emitted fragments. Deleting one must
# relower exactly that unit while retaining the remaining lowered functions
# and every compatible assembly fragment.
if $function_unit_cache; then
    rm -f "$cold_lowering_cache"
    printf 'corrupt\n' >"$asm_cache"
    lower_deleted_misses_before=$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)
    lower_deleted_hits_before=$(grep -c -F 'lower-hit' "$cache_dir/.generated-asm-cache-events" || true)
    run_build "$cache_dir/lower-deleted-recovered" "$cache_dir/lower-deleted-recovered.err" off
    lower_deleted_misses_after=$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)
    lower_deleted_hits_after=$(grep -c -F 'lower-hit' "$cache_dir/.generated-asm-cache-events" || true)
    test $((lower_deleted_misses_after - lower_deleted_misses_before)) -eq 1
    test "$lower_deleted_hits_after" -gt "$lower_deleted_hits_before"

    printf 'corrupt\n' >"$cold_lowering_cache"
    printf 'corrupt\n' >"$asm_cache"
    lower_corrupt_misses_before=$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)
    run_build "$cache_dir/lower-corrupt-recovered" "$cache_dir/lower-corrupt-recovered.err" off
    lower_corrupt_misses_after=$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)
    test $((lower_corrupt_misses_after - lower_corrupt_misses_before)) -eq 1
fi
# Linux x86 emits reusable lowering/assembly function units. The AArch64
# object lane has independently cached callable objects, exercised above.

if find "$cache_dir" \( -name '*.tmp' -o -name '*.fragment*' \) -print -quit | grep -q .; then
    echo 'AST cache left an incomplete temporary entry' >&2
    exit 1
fi

# Parsed AST identities are local to their source unit. A dependency edit
# reparses only that source; its unchanged consumer receives the new imported
# interface during analysis/lowering without paying a parser-cache miss.
unit_root="$cache_dir/unit-fixture"
mkdir "$unit_root"
printf 'def helper_value():\n    return 7\n' >"$unit_root/helper.ty"
printf 'import helper\ndef consumer():\n    return helper_value()\nprint(consumer())\n' >"$unit_root/main.ty"
run_build "$cache_dir/unit-cold" "$cache_dir/unit-cold.err" off "$unit_root/main.ty"
unit_ast_snapshot_dir=""
if $object_cache_lane; then
    unit_ast_snapshot_dir="$cache_dir/unit-ast-cold"
    mkdir "$unit_ast_snapshot_dir"
    for ast_file in "$cache_dir"/*.ast; do
        test -f "$ast_file"
        cp "$ast_file" "$unit_ast_snapshot_dir/${ast_file##*/}"
    done
fi
unit_ast_inode_snapshot="$cache_dir/unit-ast-cold.inodes"
for ast_file in "$cache_dir"/*.ast; do
    test -f "$ast_file"
    printf '%s %s\n' "${ast_file##*/}" "$(cache_inode "$ast_file")" >>"$unit_ast_inode_snapshot"
done
run_build "$cache_dir/unit-warm" "$cache_dir/unit-warm.err" off "$unit_root/main.ty"
if $object_cache_lane; then
    for ast_file in "$cache_dir"/*.ast; do
        test -f "$unit_ast_snapshot_dir/${ast_file##*/}"
        cmp "$unit_ast_snapshot_dir/${ast_file##*/}" "$ast_file"
    done
    for ast_file in "$unit_ast_snapshot_dir"/*.ast; do
        test -f "$cache_dir/${ast_file##*/}"
    done
fi
while read -r ast_name ast_inode; do
    test "$(cache_inode "$cache_dir/$ast_name")" = "$ast_inode"
done <"$unit_ast_inode_snapshot"
printf 'def helper_value():\n    return 8\n' >"$unit_root/helper.ty"
dependent_ast_units_before=$(find "$cache_dir" -type f -name '*.ast' ! -path "$context_cache_dir/*" -print | wc -l | tr -d ' ')
dependent_misses_before=$(grep -c -F 'unit-miss' "$cache_dir/.generated-asm-cache-events" || true)
dependent_hits_before=$(grep -c -F 'unit-hit' "$cache_dir/.generated-asm-cache-events" || true)
dependent_lower_misses_before=$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)
dependent_lower_hits_before=$(grep -c -F 'lower-hit' "$cache_dir/.generated-asm-cache-events" || true)
run_build "$cache_dir/unit-dependent-change" "$cache_dir/unit-dependent-change.err" off "$unit_root/main.ty"
dependent_ast_units_after=$(find "$cache_dir" -type f -name '*.ast' ! -path "$context_cache_dir/*" -print | wc -l | tr -d ' ')
test $((dependent_ast_units_after - dependent_ast_units_before)) -eq 1
dependent_misses_after=$(grep -c -F 'unit-miss' "$cache_dir/.generated-asm-cache-events" || true)
dependent_hits_after=$(grep -c -F 'unit-hit' "$cache_dir/.generated-asm-cache-events" || true)
dependent_lower_misses_after=$(grep -c -F 'lower-miss' "$cache_dir/.generated-asm-cache-events" || true)
dependent_lower_hits_after=$(grep -c -F 'lower-hit' "$cache_dir/.generated-asm-cache-events" || true)
if $function_unit_cache; then
    # This is an implementation-only edit: helper_value keeps its exported
    # name and signature. The parsed importer, its lowering unit, and program
    # metadata therefore remain reusable; only helper's own unit is rebuilt.
    # Public-interface edits are covered by the dedicated module-interface
    # fingerprint gate in the self-hosted compiler suite.
    test $((dependent_misses_after - dependent_misses_before)) -eq 1
    test "$dependent_hits_after" -gt "$dependent_hits_before"
    test $((dependent_lower_misses_after - dependent_lower_misses_before)) -eq 1
    test "$dependent_lower_hits_after" -gt "$dependent_lower_hits_before"
fi

cold_real=$(tail -n 1 "$cache_dir/cold.time")
warm_real=$(tail -n 1 "$cache_dir/warm.time")
test -n "$cold_real"
test -n "$warm_real"
awk -v cold="$cold_real" -v warm="$warm_real" 'BEGIN { exit !(warm < cold) }'
echo "parsed AST, verified lowering-unit, and generated-assembly caches: cold, warm reuse, module/option invalidation, corruption recovery, deterministic output, and timing evidence passed (cold=${cold_real} warm=${warm_real})"
