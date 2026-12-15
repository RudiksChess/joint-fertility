#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 scripts/diagonal.cpp -o "$tmp/diagonal"
"$tmp/diagonal" 8 > "$tmp/results"
diff -u scripts/diagonal.txt "$tmp/results"
python3 scripts/verify-diagonal.py
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 scripts/middle.cpp -o "$tmp/middle"
"$tmp/middle" 12 > "$tmp/blocks"
diff -u scripts/middle.txt "$tmp/blocks"
python3 scripts/check-middle.py
