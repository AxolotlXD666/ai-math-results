#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 1 ]; then
  echo "usage: $0 <lean-dir>" >&2
  exit 2
fi
cd "$1"

if [ ! -f Audit.lean ]; then
  echo "::error file=$PWD/Audit.lean::Audit.lean not found"
  exit 1
fi

set +e
output=$(lake env lean Audit.lean 2>&1)
rc=$?
set -e
echo "$output"
if [ "$rc" -ne 0 ]; then
  echo "::error::lean exited with status $rc"
  exit 1
fi

if echo "$output" | grep -Eq 'sorryAx|ofReduceBool|trustCompiler'; then
  echo "::error::forbidden axiom detected (sorryAx / ofReduceBool / trustCompiler)"
  exit 1
fi

seen=0
while IFS= read -r line; do
  case "$line" in
    *"does not depend on any axioms"*)
      seen=$((seen+1))
      ;;
    *"depends on axioms:"*)
      seen=$((seen+1))
      axs=$(printf '%s\n' "$line" | sed -E 's/.*depends on axioms: \[(.*)\]/\1/' | tr -d ' ')
      IFS=',' read -r -a arr <<< "$axs"
      for a in "${arr[@]}"; do
        case "$a" in
          ""|propext|Classical.choice|Quot.sound) ;;
          *) echo "::error::unexpected axiom: $a"; exit 1 ;;
        esac
      done
      ;;
  esac
done <<< "$output"

if [ "$seen" -eq 0 ]; then
  echo "::error::no '#print axioms' output found"
  exit 1
fi
echo "Axiom audit passed ($seen theorem(s))."
