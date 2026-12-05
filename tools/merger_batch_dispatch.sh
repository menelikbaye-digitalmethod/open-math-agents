# The batch checker answers every pull request whose check-proof run never happened (startup_failure, or a
# first-time contributor's run stuck at action_required). Its */30 schedule is dropped by GitHub under load: on
# 30 Nov no batch-check run started from 02:53 to 07:45 UTC, so new PRs waited hours without a verdict. The merger
# asks for one itself after 30 minutes idle. On 2 Dec GitHub marked a dispatch as started at enqueue time
# and still listed zero jobs 68 minutes later. Recover such a run only after checking for jobs and a live
# predecessor. A failed dispatch can still enqueue work, so space recovery requests by the same interval.
# Needs: GH_BIN GH_TOKEN_BASE REPO ROOT. Prints one line per dispatch attempt.
BATCH_DISPATCH_GAP=${BATCH_DISPATCH_GAP:-1800}
batch_check_get() {
  local remaining=$(($1 - SECONDS))
  shift
  (( remaining > 0 )) || return 1
  GH_TOKEN="$GH_TOKEN_BASE" timeout "$remaining" "$GH_BIN" api "repos/$REPO/$1" "${@:2}" 2>/dev/null
}
batch_check_state() {  # busy, queued <run IDs to inspect>, or the epoch of the latest start
  local runs
  runs=$(batch_check_get "$2" 'actions/workflows/batch-check.yml/runs?per_page=20') || return 1
  jq -er --argjson cutoff "$(($1 - BATCH_DISPATCH_GAP))" '
    .workflow_runs | arrays | [.[] | select(.status != "completed")] as $unfinished
    | if ($unfinished | length) == 0 then
        (map((.run_started_at // .created_at) | fromdateiso8601) | max // 0)
      elif any(.[]; (.status != "completed" and .status != "queued" and .status != "pending") or
          ((.updated_at // .run_started_at // .created_at) | fromdateiso8601) > $cutoff) then "busy"
      else "queued " + ($unfinished | map(.id | tostring) | join(" ")) end' <<< "$runs"
}
request_batch_check() {  # $1: now (epoch seconds)
  # Share the original one-minute read timeout across probes so a stalled API cannot hold up the poller.
  local now=$1 read_deadline=$((SECONDS + 60)) st reason last id idle
  local -a queued
  st=$(batch_check_state "$now" "$read_deadline") || return 0
  if [[ $st == "queued "* ]]; then
    if [[ -f "$ROOT/batch-check-recovery-at" ]]; then
      read -r last < "$ROOT/batch-check-recovery-at" || return 0
      [[ $last =~ ^[0-9]+$ ]] && (( now - last >= BATCH_DISPATCH_GAP )) || return 0
    fi
    read -r -a queued <<< "${st#queued }"
    for id in "${queued[@]}"; do
      [[ $id =~ ^[1-9][0-9]*$ ]] || return 0
      idle=$(batch_check_get "$read_deadline" "actions/runs/$id/jobs?filter=latest&per_page=1" \
        --jq '.total_count == 0 and .jobs == []') || return 0
      [[ $idle == true ]] || return 0
    done
    # A rerun of an older workflow can be active outside the 20 most recently created runs.
    idle=$(batch_check_get "$read_deadline" 'actions/workflows/batch-check.yml/runs?status=in_progress&per_page=1' \
      --jq '.total_count == 0 and .workflow_runs == []') || return 0
    [[ $idle == true ]] || return 0
    printf '%s\n' "$now" > "$ROOT/batch-check-recovery-at.tmp" &&
      mv "$ROOT/batch-check-recovery-at.tmp" "$ROOT/batch-check-recovery-at" || return 0
    reason="queued without jobs for at least $(( BATCH_DISPATCH_GAP / 60 )) min"
  else
    [[ $st =~ ^[0-9]+$ ]] && (( now - st >= BATCH_DISPATCH_GAP )) || return 0
    reason="last run started $(( (now - st) / 60 )) min ago"
  fi
  if GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api -X POST "repos/$REPO/actions/workflows/batch-check.yml/dispatches" -f ref=main >/dev/null 2>&1; then
    echo "$(date -u +%H:%M:%S) merger: batch-check requested ($reason)"
  else
    echo "$(date -u +%H:%M:%S) merger: batch-check request refused"
  fi
}
