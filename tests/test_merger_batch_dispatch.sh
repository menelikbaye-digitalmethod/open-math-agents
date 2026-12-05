#!/usr/bin/env bash
# Exercise the merger's batch-check dispatcher with GitHub run and job responses.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/gh" <<'EOF'
#!/usr/bin/env bash
# GET serves the requested fixture, POST records the dispatch (also on an ambiguous 502).
[[ $1 == api ]] || exit 9; shift
if [[ $1 == -X ]]; then echo "$*" >> "$FAKE_DIR/posts"; exit "${FAKE_POST_RC:-0}"; fi
[[ -e $FAKE_DIR/fail ]] && exit 1
url=$1; shift
case "$url" in
  'repos/owner/repo/actions/workflows/batch-check.yml/runs?per_page=20') data=$FAKE_DIR/runs.json ;;
  'repos/owner/repo/actions/workflows/batch-check.yml/runs?status=in_progress&per_page=1') data=$FAKE_DIR/active.json ;;
  repos/owner/repo/actions/runs/*/jobs\?filter=latest\&per_page=1)
    id=${url#*/actions/runs/}
    data=$FAKE_DIR/jobs-${id%%/*}.json ;;
  *) exit 9 ;;
esac
[[ -f $data ]] || exit 1
if (($# == 0)); then
  cat "$data"
else
  [[ $1 == --jq ]] || exit 9
  jq -r "$2" "$data"
fi
EOF
chmod +x "$T/gh"
export GH_BIN="$T/gh" GH_TOKEN_BASE=x REPO=owner/repo FAKE_DIR=$T ROOT=$T
source "$repo/tools/merger_batch_dispatch.sh"
now=$(date -u +%s)
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
runs() {  # status:created_offset:started_offset[:updated_offset], newest run first
  local a=() row r status created started updated id=100
  for r in "$@"; do
    IFS=: read -r status created started updated <<< "$r"
    printf -v row '{"id":%d,"status":"%s","created_at":"%s","run_started_at":"%s","updated_at":"%s"}' \
      "$id" "$status" "$(iso $((now - created)))" "$(iso $((now - started)))" "$(iso $((now - ${updated:-started})))"
    a+=("$row")
    id=$((id + 1))
  done
  local IFS=,; echo "{\"workflow_runs\":[${a[*]}]}" > "$T/runs.json"
}
expect() {  # expected number of dispatches and an optional fragment of the diagnostic
  local count=0 wanted=${2:-}
  if [[ -e $T/posts ]]; then count=$(awk 'END { print NR }' "$T/posts"); fi
  if (( count == $1 )); then
    if [[ -z $wanted && -z $out ]] || [[ -n $wanted && $out == *"$wanted"* ]]; then return 0; fi
  fi
  printf 'line %s: expected %s dispatches and "%s", got %s and "%s"\n' "${BASH_LINENO[0]}" "$1" "$wanted" "$count" "$out" >&2
  exit 1
}
echo '{"total_count":0,"workflow_runs":[]}' > "$T/active.json"
echo '{"total_count":0,"jobs":[]}' > "$T/jobs-100.json"

# last run started 40 min ago, completed: dispatch
runs completed:2500:2400 completed:5000:4900
out=$(request_batch_check "$now"); expect 1 "batch-check requested (last run started 40 min ago)"
grep -q 'batch-check.yml/dispatches -f ref=main' "$T/posts"
# started 20 min ago: nothing
runs completed:1300:1200
out=$(request_batch_check "$now"); expect 1
# one in progress (started an hour ago), or queued: busy
runs in_progress:3700:3600 completed:9000:8900
out=$(request_batch_check "$now"); expect 1
runs queued:600:600 completed:9000:8900
out=$(request_batch_check "$now"); expect 1
# In the Dec 2 incident GitHub set run_started_at on a queued run, but the jobs API
# still showed zero jobs after 68 minutes. A healthy checker can queue this long
# behind its predecessor, so an older active run (even outside the list) must veto.
runs queued:4080:4080 in_progress:25000:24900
out=$(request_batch_check "$now"); expect 1
# Once the predecessor finishes, GitHub gets time to assign the waiting run.
runs queued:4080:4080 completed:30000:29900:60
out=$(request_batch_check "$now"); expect 1
runs queued:4080:4080 completed:30000:29900
echo '{"total_count":1,"workflow_runs":[{"id":42}]}' > "$T/active.json"
out=$(request_batch_check "$now"); expect 1
echo '{"total_count":0,"workflow_runs":[]}' > "$T/active.json"
echo '{"total_count":1,"jobs":[{"status":"queued"}]}' > "$T/jobs-100.json"
out=$(request_batch_check "$now"); expect 1
rm "$T/jobs-100.json"
out=$(request_batch_check "$now"); expect 1
echo '{}' > "$T/jobs-100.json"
out=$(request_batch_check "$now"); expect 1
echo '{"total_count":0,"jobs":[]}' > "$T/jobs-100.json"
# A new attempt of an old run gets its full grace period.
runs queued:4080:4080 queued:30000:29900:25
out=$(request_batch_check "$now"); expect 1
# Check every unfinished run before dispatching; a job on the second run holds.
runs queued:4080:4080 pending:6000:6000
echo '{"total_count":1,"jobs":[{"status":"in_progress"}]}' > "$T/jobs-101.json"
out=$(request_batch_check "$now"); expect 1
echo '{"total_count":0,"jobs":[]}' > "$T/jobs-101.json"
out=$(FAKE_POST_RC=1 request_batch_check "$now"); expect 2 "request refused"
# The slow poll invokes this function through a pipe. A 502 may have enqueued the run.
out=$(request_batch_check "$((now + 300))" | cat); expect 2
out=$(request_batch_check "$((now + 1800))"); expect 3 requested
# A run that was already stale under the original four-hour rule still recovers.
runs queued:20000:20000 completed:21000:20900
out=$(request_batch_check "$((now + 3600))"); expect 4 requested
runs in_progress:20000:20000 completed:30000:29900
out=$(request_batch_check "$((now + 5400))"); expect 4
# no run at all: dispatch
echo '{"workflow_runs":[]}' > "$T/runs.json"
out=$(request_batch_check "$now"); expect 5 requested
# the API fails: no dispatch, no error
runs completed:9000:8900; touch "$T/fail"
out=$(request_batch_check "$now"); expect 5; rm "$T/fail"
# a refused dispatch is reported, and the function still succeeds
out=$(FAKE_POST_RC=1 request_batch_check "$now"); expect 6 "request refused"
echo "batch-check dispatch: idle, busy, jobless runs, rerun grace, uncertain responses and cooldown passed."
