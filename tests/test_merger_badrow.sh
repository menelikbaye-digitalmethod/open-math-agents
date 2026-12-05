#!/usr/bin/env bash
# The dispatcher drops a queue row whose id cannot name a turn or a done/ marker (30 Nov: a GitHub 404 body glued to
# a batch row id paused every admission for 30 s, again and again, once it reached the head of the queue) and admits
# the next row in the same pass. Delivered batch rows also leave the slot free for the next live row.
# Runs the real dispatch block of tools/merger_loop.sh.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap 'touch "$ROOT/finish"; wait; rm -rf "$ROOT"' EXIT
mkdir -p "$ROOT/base/.github" "$ROOT/done" "$ROOT/review-rows" "$ROOT/order"
cd "$ROOT" || exit 1
touch queue.tsv verdicts.log
source "$repo/tools/merger_workers.sh"
source "$repo/tools/merger_handoff.sh"
source "$repo/tools/merger_order.sh"
source "$repo/tools/merger_pick.sh"
sed -n '/^  # every free slot takes/,/^  sleep 1/{ /^  sleep 1/!p; }' "$repo/tools/merger_loop.sh" > admit.sh
grep -q 'dropped a malformed row' admit.sh || { echo "dispatcher has no malformed-row guard"; exit 1; }
NOW=$(date +%s); expiry=$(( NOW + 3600 ))
SLOTS=2; MAXS=2; SZ=100; HIGH_SLOT=0; QI=0; LAST_QSAVE=$NOW; START=0
ORDER_DIR="$ROOT/order"; ORDER_ROWS="$ROOT/review-rows"; ORDER_SEQ=0; ORDER_ADMIT_AFTER=0; LAST_ORDER_RETRY=$NOW
declare -A SPID=() SLOT_TICKET=() SLOT_HEADS=() SLOT_ROW=() SLOT_FAST=()
declare -A SYNCED=() SYNCED_AT=() SYNC_RETRY=() SYNC_PIDS=() SYNC_REVS=()
TOOLS_REV=one; COLD_SYNC=""
for slot in 1 2; do mkdir -p "$ROOT/base_$slot"; SYNCED[$slot]=$TOOLS_REV; SYNCED_AT[$slot]=$NOW; done
echo "use $expiry" > "$ROOT/base/.github/merger-review-order"
df() { printf 'heading\nvolume 1 2 90000 4 /\n'; }
verdict() { while [[ ! -e "$ROOT/finish" ]]; do sleep .05; done; }
bad='{"message":"Not Found","documentation_url":"https://docs.github.com/rest","status":"404"}b7-0000000000000000000000000000000000000007'
QL=()
printf -v row '%s\t%040d\t3\thttps://github.com/o/r/actions/runs/9#pr-7-000000000000\t2026-01-01T00:00:00Z\tsuccess\tbatch #7\tbatch' "$bad" 7
QL+=("$row")
# An independent check delivered these exact heads after their batch rows were
# queued. A cold runner has no artifacts for either. Both free slots can still
# take live work in this dispatch pass.
REPO=o/r
for n in 6 7; do
  printf -v sha '%040d' "$n"
  id="b$n-${sha:0:12}"; conc=success
  if [[ $n == 7 ]]; then id+=-r1796000000; conc=failure; fi
  touch "done/pr.$n.$sha"
  printf -v row '%s\t%s\t3\thttps://github.com/o/r/actions/runs/10#pr-%s-%.12s\t2026-01-01T00:00:00Z\t%s\tbatch #%s\tbatch' "$id" "$sha" "$n" "$sha" "$conc" "$n"
  QL+=("$row")
done
for n in 8 9; do
  printf -v row '%s\t%040d\t1\turl\t2026-01-01T00:00:00Z\tsuccess\tcheck-proof #%s\t' "$n" "$n" "$n"; QL+=("$row")
done
NOW=$(( NOW + 1 )); source ./admit.sh
grep -q 'queue: dropped a malformed row: {"message":"Not Found"' merger_out.txt || { echo "row not dropped"; exit 1; }
! grep -q 'review admission deferred' merger_out.txt 2>/dev/null || { echo "admissions were deferred"; exit 1; }
[[ $ORDER_ADMIT_AFTER == 0 && $QI == 5 && $BUSY == 2 && -e done/8.1 && -e done/9.1 ]] || { echo "next rows not admitted: QI=$QI BUSY=$BUSY"; exit 1; }
[[ -f done/b6-000000000000.3 && -f done/b7-000000000000-r1796000000.3 && $ORDER_SEQ == 2 ]] || { echo "delivered batch rows took a turn"; exit 1; }
# the saved queue no longer holds it
printf '%s\n' "${QL[@]:$QI}" | grep -q 'Not Found' && { echo "row still queued"; exit 1; }
echo "dispatcher: malformed row dropped, delivered batch rows retired, next rows admitted."

touch "$ROOT/finish"; wait; rm "$ROOT/finish"
sha=$(printf '%040x' 12); id="b12-${sha:0:12}-r100"
url="https://github.com/$REPO/actions/runs/10#pr-12-${sha:0:12}"
mkdir -p base/tools base_1/tools base_2/tools "batch/$id" writer-turns
policy=base/tools/merger_hold.txt
printf '# 13 is discussed here\n  12  # maintainer hold\n1-4\n' > "$policy"
cp "$policy" base_1/tools/merger_hold.txt; cp "$policy" base_2/tools/merger_hold.txt
echo 12 > "batch/$id/pr.txt"; echo '{"verdict":"accepted"}' > "batch/$id/verdict.json"
load_manual_pr_holds
[[ -n ${MANUALLY_HELD_PRS[12]:-} && -z ${MANUALLY_HELD_PRS[13]:-} && -z ${MANUALLY_HELD_PRS[14]:-} ]] || exit 1
held() { defer_manually_held_batch "$id" "$sha" 3 "${1:-$url}" 'batch #12' "${2:-batch}" 1; }
expect_worker() { if held "$@"; then echo "expected a worker for this batch row" >&2; exit 1; fi; }
expect_worker https://example.invalid
expect_worker "$url" remerge
for path in "$ORDER_ROWS/$id.3" "writer-turns/$id.3" "done/pr.12.$sha"; do
  touch "$path"; expect_worker; rm "$path"
done
mv "batch/$id/verdict.json" saved-verdict; expect_worker; mv saved-verdict "batch/$id/verdict.json"
echo 13 > "batch/$id/pr.txt"; expect_worker; echo 12 > "batch/$id/pr.txt"
echo 13 > base_1/tools/merger_hold.txt; expect_worker; cp "$policy" base_1/tools/merger_hold.txt
echo 13 > "$policy"; expect_worker; cp base_1/tools/merger_hold.txt "$policy"

printf -v manual_row '%s\t%s\t3\t%s\t2026-01-01T00:00:00Z\tsuccess\tbatch #12\tbatch' "$id" "$sha" "$url"
QL+=("$manual_row")
for n in 20 21; do
  printf -v row '%s\t%040d\t1\turl\t2026-01-01T00:00:00Z\tsuccess\tcheck-proof #%s\t' "$n" "$n" "$n"
  QL+=("$row")
done
before=$ORDER_SEQ; source ./admit.sh
[[ $QI == ${#QL[@]} && $ORDER_SEQ == $(( before + 2 )) && -e done/20.1 && -e done/21.1 ]] || exit 1
[[ ! -e done/$id.3 && ! -e done/pr.12.$sha && ! -e "$ORDER_ROWS/$id.3" ]] || exit 1
grep -Fq "#12 run $id.3: held (tools/merger_hold.txt), review slot left available" vlog.txt || exit 1

# The batch scan reoffers the same run. Removing the hold admits it normally.
touch "$ROOT/finish"; wait
: > "$policy"; cp "$policy" base_1/tools/merger_hold.txt
load_manual_pr_holds; QL+=("$manual_row"); source ./admit.sh
[[ $QI == ${#QL[@]} && $ORDER_SEQ == $(( before + 3 )) && -e done/$id.3 ]] || exit 1
echo "dispatcher: manual batch hold leaves both slots available and releases the original run."
