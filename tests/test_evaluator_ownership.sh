#!/bin/sh
set -eu

root_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
fixture="$root_dir/tests/fixtures/evaluator_native_ir_ownership.ty"
x86_fixture="$root_dir/../tyrion/evaluator_x86_primitive_ids.ty"

"$root_dir/build/tyrionc" --stmt-eval-selftest "$fixture" 7
"$root_dir/build/tyrionc" --exec "$x86_fixture" main | grep -F 'return=7' >/dev/null
"$root_dir/build/tyrionc" --exec "$fixture" mutable_local_append_regression | grep -F 'return=2109665' >/dev/null

echo 'evaluator ownership: builder, nested index, argument, return, lambda callbacks, direct-local COW append, and x86 primitive inventory passed'
