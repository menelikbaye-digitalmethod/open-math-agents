#!/usr/bin/env bash
# tools/site_lane.sh (batch-pr.yml's "site-<n>" jobs) against a mock site (tests/mock_site.py) and a stub
# tools/site_batch.sh: claims back to back while the queue is long, each with the lane's list of open batches, the loop's
# deadline rule and landing gap; nothing claimed while the queue is short, and the lane stops after a while; a claim
# with nothing to check is followed by the next at once, up to a bound; receipt numbers reused stop the lane with an
# error annotation; the workflow runs the lanes beside the shards and does not restart from them.
# Run: bash tests/test_site_lane.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

mkdir -p "$fx/bin" "$fx/repo/tools" "$fx/ws"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then echo x >> "$fx/searches"; jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# one open batch, opened long ago, listing its file
cat > "$fx/search.json" <<'EOF'
{"total_count": 1, "incomplete_results": false, "items": [{"number": 7, "title": "[batch] 1 files", "user": {"login": "bob"},
 "created_at": "2026-11-01T00:00:00Z", "updated_at": "2026-11-01T00:00:00Z", "body": "| `proofs/x.lean` | x |"}]}
EOF
cp "$here/tools/site_lane.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
# the stub claim: records what it was given, then behaves as $fx/mode says (exit code, landed count)
cat > "$fx/repo/tools/site_batch.sh" <<EOF
#!/usr/bin/env bash
n=\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/calls"
printf '%s %s %s %s %s\n' "\${SITE_DEADLINE:-none}" "\${SITE_OPEN_QUEUE_AT:-none}" "\${BATCH_PUSH_GAP:-none}" "\${BC}" \
  "\$( [[ -r \${SITE_OPEN_QUEUE:-/none} ]] && cat "\$SITE_OPEN_QUEUE" "\$SITE_OPEN_QUEUE.paths" | tr '\n\t' '  ' )" >> "$fx/given"
read -r rc landed < "$fx/mode"
case \$rc in
  5) echo "the site's receipt numbers are reused (its database restored?): receipt 3 landed on main as x; nothing lands until it is put right" >&2 ;;
  empty) echo "00:00:00 the site's queue is empty" >&2; rc=0 ;;
  *) echo "00:00:00 claim c1\$n: 4 files, \$landed landed" >&2 ;;
esac
exit \$rc
EOF
lane() { rm -f "$fx/calls" "$fx/given" "$fx/searches"; RC=0
  WS="$fx/ws" BC="$fx/bc" SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=0 "$@" bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" || RC=$?; }
calls() { cat "$fx/calls" 2>/dev/null || echo 0; }

# 1. A long queue: claims back to back for the lane's time, each with the lane's list of open batches (listed once,
# not for every claim), the deadline after the lane's end (SITE_DEADLINE_AFTER_LOOP) and the landing gap.
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"; echo "0 2" > "$fx/mode"
t0=$(date +%s)
lane env SITE_LANE_SECONDS=3
(( RC == 0 )) || fail "the lane's exit: $RC ($(tail -3 "$fx/err"))"
(( $(calls) >= 3 )) || fail "claims back to back: $(calls) claims in 3 s"
[[ $(wc -l < "$fx/searches" 2>/dev/null) == 2 ]] || fail "the open batches listed once (two searches: by opening, then updated) for $(calls) claims: $(wc -l < "$fx/searches" 2>/dev/null) searches"
read -r d at gap bc listed < "$fx/given"
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 4200 && d - t0 <= 4210 )) || fail "the claim's deadline: $d (lane started $t0)"
[[ $at =~ ^[0-9]+$ ]] && (( at >= t0 && at <= t0 + 3 )) || fail "the list's time handed to the claim: $at"
[[ $gap == 150 ]] || fail "the landing gap: $gap"
[[ $bc == "$fx/bc.site" ]] || fail "the claim's work directory: $bc"
[[ $listed == *"7 bob 2026-11-01T00:00:00Z"*"proofs/x.lean"* ]] || fail "the list handed to the claim: $listed"
grep -q "site lane: $(calls) claims, $(( 2 * $(calls) )) files landed" "$fx/err" || fail "the lane's summary: $(tail -1 "$fx/err")"

# 2. A short queue: nothing claimed; the lane looks again, then stops once it has stayed short for the idle limit.
echo '{"queued": 10}' > "$MOCK_SITE/counts.json"
lane env SITE_LANE_SECONDS=30 SITE_LANE_MIN_QUEUED=500 SITE_LANE_IDLE_EXIT_MINUTES=0
(( RC == 0 && $(calls) == 0 )) || fail "a short queue: rc $RC, $(calls) claims"
grep -q "under 500 receipts for 0 minutes (10 now): the lane stops" "$fx/err" || fail "a short queue stops the lane: $(tail -2 "$fx/err")"
# the queue's length unreadable (an older site): counted as long
rm -f "$MOCK_SITE/counts.json"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_EXIT_MINUTES=0
(( $(calls) >= 1 )) || fail "the queue's length unreadable: no claim"
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"

# 3. Receipt numbers reused (exit 5): an error annotation on the run, and no further claim.
echo "5 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=30
(( RC == 0 && $(calls) == 1 )) || fail "receipt numbers reused: rc $RC, $(calls) claims"
grep -q '^::error title=Site queue halted::site_batch.sh: .*receipt numbers are reused' "$fx/out" || fail "no error annotation: $(cat "$fx/out")"

# 4. Nothing reached a check (exit 6): the next claim at once, SITE_LANE_EMPTY_CLAIMS in a row, then a pause.
echo "6 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_EMPTY_CLAIMS=3 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 3 )) || fail "claims with nothing to check: $(calls) before the pause (want 3)"
grep -q "3 claims in a row with nothing to check" "$fx/err" || fail "the pause after empty claims: $(tail -2 "$fx/err")"
# a queue with nothing claimable: a pause after the claim
echo "empty 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 1 )) || fail "an empty claim: $(calls) claims (want 1, then the pause)"

# 5. The workflow: the lanes run in the loop's matrix beside the six shards (never for a maintainer's run), take the
# site lane's branch, and never start the next run themselves.
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'EOF' || fail "batch-pr.yml"
import sys, yaml
w = yaml.safe_load(open(sys.argv[1]))
job = w["jobs"]["batch"]
m = job["strategy"]["matrix"]["shard"]
assert "'[0, 1, 2, 3, 4, 5, \"site-0\", \"site-1\"]'" in m and "'[0]'" in m, m
steps = {s.get("name"): s for s in job["steps"]}
work = steps["Check and land the batch"]
assert work["env"]["SHARD"] == "${{ matrix.shard }}"
run = work["run"]
assert run.index("CREDIT_ONLY == 1") < run.index("$SHARD == site-*") < run.index("BATCH_SHARDS=6"), run
assert "bash tools/site_lane.sh" in run
assert "!startsWith(format('{0}', matrix.shard), 'site-')" in steps["Start the next loop"]["if"]
EOF

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane: all checks passed"
