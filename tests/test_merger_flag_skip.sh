#!/usr/bin/env bash
# Runs of a PR head held for a flagged statement are not dispatched again while the hold would recur on main
# (tools/flagged_hold.sh flaghold_note / flaghold_skip_set, tools/merger_pick.sh skip_flagged_holds): same review-file
# blobs, or the id still flagged in one of them; no proof of the id; same head; at most 6 h. Skipped rows get no done/
# marker. A lifted flag, a proof, a malformed review file or a new head make the run eligible again; other rows
# (another head, another PR, remerge, a head with its verdict) are never skipped. verdict() saves the context after both
# kinds of hold and drops it on release; the merger state carries the holds over a hand-over.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/flagged_hold.sh"
source "$root/tools/merger_pick.sh"
fail() { echo "FAIL: $*" >&2; exit 1; }
ROOT="$tmp/r"; mkdir -p "$ROOT/done" "$ROOT/base/content"
git -C "$ROOT/base" init -q -b main
commit() { git -C "$ROOT/base" add -A; git -C "$ROOT/base" -c user.email=t@e -c user.name=t commit -qm "$1"; }
review() { printf '{"flagged": {%s}}\n' "$1" > "$ROOT/base/content/open_review.json"; commit review; }
review '"mo-1": {"reason": "vacuous"}, "oeis-a1": {}'
SHA=$(printf "a%039x" 7); SHB=$(printf "b%039x" 8)
NOW=$(date -u +%s)

# --- flaghold_note: saved only for a statement flagged on main right now
flaghold_note "$ROOT" 7 "$SHA" mo-1 || fail "note refused a flagged id"
read -r v pr head id or cr pf t < "$ROOT/flaghold/7.$SHA.ctx"
[[ $v == v1 && $pr == 7 && $head == "$SHA" && $id == mo-1 && $cr == - && $pf == - && $t =~ ^[0-9]{10}$ ]] || fail "ctx format"
[[ $or == "$(git -C "$ROOT/base" rev-parse HEAD:content/open_review.json)" ]] || fail "ctx blob"
if flaghold_note "$ROOT" 9 "$SHA" mo-404; then fail "noted an id that is not flagged"; fi
[[ ! -e "$ROOT/flaghold/9.$SHA.ctx" ]] || fail "ctx for an unflagged id"
if flaghold_note "$ROOT" 9 "$SHA" '../x'; then fail "noted a path"; fi

# --- the dispatcher's filter
row() { printf '%s\t%s\t%s\turl\t2026-12-01T00:00:00Z\t%s\t%s\t%s' "$1" "$2" "$3" "$4" "$5" "${6:-}"; }
held_check=$(row 4001 "$SHA" 1 success 'check-proof #7')
held_fail=$(row 4002 "$SHA" 1 failure 'check-proof #7')
held_batch=$(row "b7-${SHA:0:12}" "$SHA" 3 success 'batch #7' batch)
held_batch_r=$(row "b7-${SHA:0:12}-r2" "$SHA" 3 success 'batch #7' batch)
new_head=$(row 4003 "$SHB" 1 success 'check-proof #7')
other_pr=$(row 4004 "$SHA" 1 success 'check-proof #8')
remerge=$(row 4005 "$SHA" 1 success 'check-proof #7' remerge)
odd_batch=$(row "b7-${SHB:0:12}" "$SHA" 3 success 'batch #7' batch)
ALL=("$held_check" "$held_fail" "$held_batch" "$held_batch_r" "$new_head" "$other_pr" "$remerge" "$odd_batch")
KEEP=("$new_head" "$other_pr" "$remerge" "$odd_batch")
load() {  # the production path: spool -> next.tsv -> load_sorted_merger_queue
  ( cd "$ROOT" && : > next.tsv && for r in "$@"; do printf '1\t7\t%s\n' "$r" >> next.tsv; done )
  touch "$ROOT/spool.c"; printf '%s\n' "$ROOT/spool.c" > "$ROOT/spool.list"
  QL=(); QI=0; DROPPED=0; NOW=$(date -u +%s)   # the dispatcher sets NOW every pass
  pushd "$ROOT" >/dev/null; load_sorted_merger_queue; popd >/dev/null
}
has() { local r; for r in "${QL[@]}"; do [[ $r == "$1" ]] && return 0; done; return 1; }
expect_skip() {  # $1 how many skipped; the kept rows are always there
  load "${ALL[@]}"
  [[ $FLAG_SKIPPED == "$1" ]] || fail "$2: skipped $FLAG_SKIPPED, expected $1"
  [[ ${#QL[@]} == $(( ${#ALL[@]} - $1 )) ]] || fail "$2: ${#QL[@]} rows left"
  local r; for r in "${KEEP[@]}"; do has "$r" || fail "$2: dropped a row that must stay"; done
  [[ -z $(ls "$ROOT/done") ]] || fail "$2: a skipped row was marked done"
  [[ ! -e "$ROOT/spool.c" ]] || fail "$2: spool not consumed"
}
expect_skip 4 "unchanged since the hold"
# A recovered worker owns its saved row until it finishes. A saved writer turn
# also blocks later writers for the same file until that worker retires it.
mkdir -p "$ROOT/review-rows" "$ROOT/writer-turns"
echo "$held_check" > "$ROOT/review-rows/4001.1"
turn="$ROOT/writer-turns/b7-${SHA:0:12}-r2.3"
printf '7\tproofs/mo-1.lean\n' > "$turn"
if python3 -I "$root/tools/merger_turn.py" writer "$ROOT/writer-turns" 8 proofs/mo-1.lean; then
  fail "expected the older writer turn to block the same file"
fi
load "${ALL[@]}"
[[ $FLAG_SKIPPED == 2 ]] && has "$held_check" && has "$held_batch_r" || fail "skipped a row that still owns a turn"
rm "$ROOT/review-rows/4001.1" "$turn"
expect_skip 4 "finished turns"
# a review file changes but mo-1 stays flagged (a flag added elsewhere, its own entry edited): the hold would recur
review '"mo-1": {"reason": "vacuous"}, "oeis-a1": {}, "mo-2": {}'
expect_skip 4 "open_review.json changed, mo-1 still flagged"
review '"mo-1": {"reason": "mis-stated"}, "oeis-a1": {}, "mo-2": {}'
expect_skip 4 "mo-1's own entry edited"
# the flag is lifted: eligible at once (and the next hold notes the new blobs)
review '"oeis-a1": {}'
expect_skip 0 "flag lifted"
review '"mo-1": {"reason": "vacuous"}, "oeis-a1": {}'; flaghold_note "$ROOT" 7 "$SHA" mo-1; expect_skip 4 "flagged again"
# community_review.json: flagged there only (flagged_hold reads both files) still holds; lifted there, released
echo '{"flagged": {"mo-1": {}}}' > "$ROOT/base/content/community_review.json"; commit community
review '"oeis-a1": {}'
expect_skip 4 "flag moved to community_review.json"
echo '{"flagged": {}}' > "$ROOT/base/content/community_review.json"; commit community
expect_skip 0 "flag lifted in community_review.json"
# a key that only contains the id on a line of its own is not the id
printf '{"flagged": {"x\\nmo-1": {}}}\n' > "$ROOT/base/content/community_review.json"; commit community
expect_skip 0 "a key with a newline is not the id"
# an unreadable review file after a change: no skip (flagged_hold would not hold from it)
echo '{"flagged": {}}' > "$ROOT/base/content/community_review.json"; commit community
review '"mo-1": {}'; flaghold_note "$ROOT" 7 "$SHA" mo-1; expect_skip 4 "noted with community_review.json"
echo '{"flagged": {"mo-1": ' > "$ROOT/base/content/open_review.json"; commit broken
expect_skip 0 "open_review.json malformed"
review '"mo-1": {"reason": "vacuous"}, "oeis-a1": {}'
expect_skip 4 "repaired, mo-1 flagged"
ls "$ROOT/flaghold"/.flagged.* > /dev/null || fail "no cache of flagged ids"
[[ $(ls -a "$ROOT/flaghold" | grep -c '^\.flagged\.') == 1 ]] || fail "old caches of flagged ids kept"
# an unrelated merge on main changes nothing
mkdir -p "$ROOT/base/proofs"; echo p > "$ROOT/base/proofs/other.lean"; commit unrelated
expect_skip 4 "unrelated merge"
# a proof of the id reaches main (verdict_one.sh would now say "already on main")
echo p > "$ROOT/base/proofs/mo-1.lean"; commit proof
expect_skip 0 "proof of the id on main"
git -C "$ROOT/base" rm -q proofs/mo-1.lean; commit undo; flaghold_note "$ROOT" 7 "$SHA" mo-1
# the safety recheck: at most 6 h after the hold (OMA_FLAGHOLD_RECHECK)
read -r v pr head id or cr pf t < "$ROOT/flaghold/7.$SHA.ctx"
printf 'v1 7 %s mo-1 %s %s %s %s\n' "$SHA" "$or" "$cr" "$pf" $(( NOW - 21590 )) > "$ROOT/flaghold/7.$SHA.ctx"
expect_skip 4 "just under 6 h after the hold"
printf 'v1 7 %s mo-1 %s %s %s %s\n' "$SHA" "$or" "$cr" "$pf" $(( NOW - 21610 )) > "$ROOT/flaghold/7.$SHA.ctx"
expect_skip 0 "6 h after the hold"
flaghold_note "$ROOT" 7 "$SHA" mo-1
OMA_FLAGHOLD_RECHECK=0 expect_skip 0 "recheck interval 0 turns skipping off"
expect_skip 4 "default interval"
# a head with its verdict is never skipped (verdict() retires its run)
touch "$ROOT/done/pr.7.$SHA"; load "${ALL[@]}"; rm "$ROOT/done/pr.7.$SHA"
[[ $FLAG_SKIPPED == 0 && ${#QL[@]} == ${#ALL[@]} ]] || fail "skipped a head with its verdict"
rm -f "$ROOT/done/"*
# records that do not match their file name, malformed ones, and a future time are ignored
good=$(cat "$ROOT/flaghold/7.$SHA.ctx")
cp "$ROOT/flaghold/7.$SHA.ctx" "$ROOT/flaghold/8.$SHA.ctx"; mv "$ROOT/flaghold/7.$SHA.ctx" "$ROOT/keep"
expect_skip 0 "record under another PR's name"
rm "$ROOT/flaghold/8.$SHA.ctx"
printf '%s extra\n' "$good" > "$ROOT/flaghold/7.$SHA.ctx"; expect_skip 0 "nine fields"
sed "s/ mo-1 / mo-1\/x /" "$ROOT/keep" > "$ROOT/flaghold/7.$SHA.ctx"; expect_skip 0 "bad id"
printf 'v1 7 %s mo-1 %s %s %s %s\n' "$SHA" "$or" "$cr" "$pf" $(( NOW + 600 )) > "$ROOT/flaghold/7.$SHA.ctx"
expect_skip 0 "time in the future"
mv "$ROOT/keep" "$ROOT/flaghold/7.$SHA.ctx"; expect_skip 4 "restored"
# no readable main: nothing skipped, and the queue still loads
mv "$ROOT/base/.git" "$ROOT/git-away"; expect_skip 0 "main unreadable"; mv "$ROOT/git-away" "$ROOT/base/.git"
# the filter failing keeps every row
awk() { if [[ $* == *flagskip.count* ]]; then return 1; fi; command awk "$@"; }
expect_skip 0 "filter failed"; unset -f awk
expect_skip 4 "filter back"

# --- verdict(): the context is saved after both kinds of hold and dropped on release (as in test_merger_flag_hold.sh)
eval "$(sed -n '/^verdict() {/,/^}/p' "$root/tools/merger_loop.sh")"
rm -rf "$ROOT/flaghold"; B="$ROOT/base_1"; mkdir -p "$B/tools"
cat > "$B/tools/verdict_one.sh" <<'SH'
echo run >> "$MARK"
if [ -n "${HOLD_ID:-}" ]; then touch order_hold.flag; echo "held: statement $HOLD_ID is flagged (content/open_review.json on main)"; fi
SH
export MARK="$ROOT/runs"; : > "$MARK"
case_run() {
  mkdir -p "$ROOT/batch/$1"; echo 7 > "$ROOT/batch/$1/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$1/verdict.json"
  touch "$ROOT/done/$1.3"
  verdict "$1" "$SHA" 3 "https://example.invalid/run" 0 1 success "batch #7" batch > /dev/null
}
HOLD_ID=mo-1 case_run r1
[[ $(wc -l < "$MARK") == 1 && -s "$ROOT/flaghold/7.$SHA.ctx" && ! -e "$ROOT/done/r1.3" ]] || fail "first hold: no context"
expect_skip 4 "after the first hold"
# the hold is 6 h old: the run is dispatched, held again from the saved id, and the context renewed
printf 'v1 7 %s mo-1 %s %s %s %s\n' "$SHA" "$or" "$cr" "$pf" $(( NOW - 30000 )) > "$ROOT/flaghold/7.$SHA.ctx"
case_run r2
read -r v pr head id or2 cr2 pf2 t2 < "$ROOT/flaghold/7.$SHA.ctx"
[[ $(wc -l < "$MARK") == 1 && $t2 -ge $NOW && ! -e "$ROOT/done/r2.3" ]] || fail "re-hold did not renew the context"
# a hold that main moved under is not saved
saved_hold=$(declare -f flagged_hold)
eval "real_$saved_hold"
flagged_hold() { review '"mo-1": {}, "x": {}' >/dev/null; real_flagged_hold "$@"; }   # main moves during the check
if flaghold_note "$ROOT" 7 "$SHA" mo-1; then fail "noted a hold while main moved"; fi
eval "$saved_hold"
[[ ! -e "$ROOT/flaghold/7.$SHA.ctx" ]] || fail "stale context left after a refused note"
flaghold_note "$ROOT" 7 "$SHA" mo-1 || fail "note after main settled"
# the flag is lifted: verdict_one.sh decides, both files go
review '"x": {}'
case_run r3
[[ $(wc -l < "$MARK") == 2 && ! -e "$ROOT/flaghold/7.$SHA" && ! -e "$ROOT/flaghold/7.$SHA.ctx" && -e "$ROOT/done/pr.7.$SHA" ]] ||
  fail "release did not clear the hold"

# --- the merger state carries the holds over a hand-over
eval "$(sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$root/tools/merger_loop.sh")"
iso() { date -u -d "@$1" +%FT%TZ; }
git init -q --bare "$tmp/remote"
runner() {
  export ROOT="$tmp/$1" ORDER_ROWS="$tmp/$1/review-rows" CREDIT_RETRY_FILE="$tmp/$1/credit_retry.txt"
  mkdir -p "$ROOT/base/tools" "$ROOT/remerge" "$ROOT/done" "$ORDER_ROWS"
  git -C "$ROOT/base" init -q; git -C "$ROOT/base" remote add origin "file://$tmp/remote"
  cp "$root/tools/credit_retries.py" "$root/tools/merger_turn.py" "$ROOT/base/tools/"
  touch "$ROOT/queue.tsv" "$ROOT/vlog.txt" "$ROOT/merger_out.txt" "$CREDIT_RETRY_FILE"
}
END=$(( $(date +%s) + 600 ))
runner first
mkdir -p "$ROOT/flaghold"; echo mo-1 > "$ROOT/flaghold/7.$SHA"
ctx="v1 7 $SHA mo-1 $or - - $NOW"; echo "$ctx" > "$ROOT/flaghold/7.$SHA.ctx"
echo oeis-a1 > "$ROOT/flaghold/8.$SHB"                                         # a hold without a context
echo "v1 9 $SHA mo-1 $or - - $NOW" > "$ROOT/flaghold/9.$SHA.ctx"; echo mo-1 > "$ROOT/flaghold/9.$SHA"
sed -i "s/^v1 9 /v1 10 /" "$ROOT/flaghold/9.$SHA.ctx"                          # a context for another key
echo junk > "$ROOT/flaghold/not-a-key"
state_save > /dev/null
git -C "$tmp/remote" show merger-state:flaghold.tsv | grep -q "^7\.$SHA	mo-1	$ctx\$" || fail "state lacks the hold"
runner next
state_load > /dev/null
[[ $(cat "$ROOT/flaghold/7.$SHA") == mo-1 && $(cat "$ROOT/flaghold/7.$SHA.ctx") == "$ctx" ]] || fail "hold not restored"
[[ $(cat "$ROOT/flaghold/8.$SHB") == oeis-a1 && ! -e "$ROOT/flaghold/8.$SHB.ctx" ]] || fail "context-free hold"
[[ $(cat "$ROOT/flaghold/9.$SHA") == mo-1 && ! -e "$ROOT/flaghold/9.$SHA.ctx" ]] || fail "foreign context restored"
[[ ! -e "$ROOT/flaghold/not-a-key" ]] || fail "junk restored"
# a checkpoint from before this change (no flaghold.tsv) still restores
git -C "$ROOT/base" fetch -q origin merger-state
t=$(git -C "$ROOT/base" ls-tree FETCH_HEAD | grep -v 'flaghold.tsv' | git -C "$ROOT/base" mktree)
c=$(git -C "$ROOT/base" -c user.name=t -c user.email=t@e commit-tree "$t" -m old)
git -C "$ROOT/base" push -q --force origin "$c:refs/heads/merger-state" 2>/dev/null
runner old
state_load > /dev/null || fail "old checkpoint refused"
[[ ! -e "$ROOT/flaghold" ]] || fail "holds out of nowhere"

# A cold runner can see a held row before it has the archived batch artifact.
# Its successor still needs the original URL to recover the verdict after release.
REPO=test/repo
runner archive
mkdir -p "$ROOT/base/content" "$ROOT/flaghold"
review '"mo-1": {}'
echo mo-1 > "$ROOT/flaghold/7.$SHA"
flaghold_note "$ROOT" 7 "$SHA" mo-1
vid="b7-${SHA:0:12}"
verdict_time=$(( $(date +%s) - 86400 ))
printf -v target '%s\t%s\t3\thttps://github.com/%s/actions/runs/42#pr-7-%.12s\t%s\tsuccess\tbatch #7\tbatch' \
  "$vid" "$SHA" "$REPO" "$SHA" "$(iso "$verdict_time")"
printf '%s\n' "$target" > "$ROOT/queue.tsv"
state_save >/dev/null
runner paused
mkdir -p "$ROOT/base/.github" "$ROOT/base/content"
review '"mo-1": {}'
cp "$root/tools/batch_handover.py" "$ROOT/base/tools/"
echo "42 $END" > "$ROOT/base/.github/merger-batch-recovery"
state_load >/dev/null
load "$(cat "$ROOT/queue.tsv")"
[[ $FLAG_SKIPPED == 1 && ${#QL[@]} == 0 && ! -e "$ROOT/batch/$vid/verdict.json" ]] || fail "expected a cold, held row"
printf '%s\n' "${QL[@]:$QI}" | awk 'NF' > "$ROOT/queue.tsv"
state_save >/dev/null
runner released
state_load >/dev/null
grep -Fxq "$target" "$ROOT/restored-queue.tsv" || fail "second handover lost the archived verdict target"
[[ ! -e "$ROOT/done/$vid.3" && ! -e "$ROOT/done/pr.7.$SHA" ]] || fail "hold produced a receipt"
mkdir -p "$ROOT/base/.github" "$ROOT/base/content" "$ROOT/batchv/historical/42" "$ROOT/bin"
review '"another": {}'
cp "$root/tools/batch_handover.py" "$ROOT/base/tools/"
echo "42 $END" > "$ROOT/base/.github/merger-batch-recovery"
printf '{"pr":7,"head":"%s","t":%s,"verdict":"accepted"}\n' "$SHA" "$verdict_time" > "$ROOT/batchv/historical/42/19.jsonl"
printf '%s\trefs/pull/7/head\n%s\trefs/pull/7/merge\n' "$SHA" "$SHB" > "$ROOT/refs"
printf '#!/bin/sh\nexit 1\n' > "$ROOT/bin/gh"
printf '#!/bin/sh\n[ "$1" = ls-remote ] && cat "$ROOT/refs"\n' > "$ROOT/bin/git"
chmod +x "$ROOT/bin/"{git,gh}
start=$(date +%s)
PATH="$ROOT/bin:$PATH" REPO="$REPO" START="$start" FLOOR=$((start - 10800)) bash "$root/tools/batch_verdicts.sh" >/dev/null
[[ $(cat "$ROOT/batch/$vid/pr.txt") == 7 ]] && jq -e '.verdict == "accepted"' "$ROOT/batch/$vid/verdict.json" >/dev/null ||
  fail "original verdict did not rehydrate after release"
load "$target"
[[ $FLAG_SKIPPED == 0 && ${QL[0]:-} == "$target" ]] || fail "restored verdict still held after release"
echo 'Verified flagged-hold skipping: saved after each hold, skipped while unchanged, released on every change, kept over a hand-over.'
