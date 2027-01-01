#!/bin/sh
# Local-only paper build. No network step.
set -eu
cd "$(dirname "$0")"
if [ "$#" -gt 1 ]; then echo "usage: sh build-paper.sh [new-directory]" >&2; exit 2; fi
if [ "$#" -eq 1 ]; then
    mkdir "$1"
    target=$(cd "$1" && pwd)
else
    target=$(mktemp -d "${TMPDIR:-/tmp}/article.XXXXXXXX")
fi
cp paper/*.tex "$target/"
cd "$target"
export SOURCE_DATE_EPOCH=1798761600
echo "Review the PDF in $target"
tectonic --version
tectonic --only-cached --untrusted --keep-logs main.tex
test -s main.pdf
if grep -E 'Overfull|undefined references|Citation .*undefined|Reference .*undefined|Missing character|LaTeX Error:' main.log; then
    echo 'Check the typesetting log.' >&2
    exit 1
fi
echo 'PASS local typesetting and log checks'
