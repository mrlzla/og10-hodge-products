#!/bin/sh
# Fetch only the exact external sources in OAI-SHA256SUMS.
set -eu
cd "$(dirname "$0")"
rev=0364b3e06d1c3b91010358658966a9ae79491f15
dir=.lake/og10-openai-source
mkdir -p .lake
if [ ! -e "$dir/.git" ]; then
  git init -q "$dir"
  git -C "$dir" remote add origin https://github.com/openai/math.git
fi
if ! git -C "$dir" rev-parse --verify --quiet "$rev^{commit}" >/dev/null; then
  git -C "$dir" -c protocol.version=2 fetch -q --depth=1 --filter=blob:none origin "$rev"
fi
{
  echo /LICENSE
  echo /lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/NOTICE
  awk '{print "/lean/" $2}' OAI-SHA256SUMS
} | git -C "$dir" sparse-checkout set --no-cone --stdin
git -C "$dir" -c advice.detachedHead=false checkout -q --detach "$rev"
python3 -B prepare.py "$dir"
