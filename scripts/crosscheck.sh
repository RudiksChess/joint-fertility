#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra scripts/counts.cpp -o "$tmp/counts"
python3 scripts/crosscheck.py "$tmp/counts"
