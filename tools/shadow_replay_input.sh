#!/usr/bin/env bash
# The shadow run's input (tools/shadow_replay.mjs): the pull requests opened in a time window, as submissions in the
# order they were filed, one JSON line each: {"handle", "at", "pr", "files": [{"path", "content"}]}. Read-only: GitHub
# search for the list (split by time when a range has more than 1,000), git for the files (one fetch per 200 heads).
#   tools/shadow_replay_input.sh <from> <to> [> submissions.jsonl]     e.g. 2026-11-30T00:00:00Z 2026-11-30T06:00:00Z
# Run in a clone of the repository (any branch; it fetches into refs/oma/shadow/ and removes them afterwards).
set -euo pipefail
REPO="${REPO:-lefttosolve2/open-math-agents}"
FROM=${1:?from (ISO time)}; TO=${2:?to (ISO time)}
W=$(mktemp -d); trap 'rm -rf "$W"; git for-each-ref --format="%(refname)" refs/oma/shadow/ | while read -r r; do git update-ref -d "$r"; done' EXIT
python3 -I - "$REPO" "$FROM" "$TO" "$W/prs.tsv" <<'PY'
import datetime as dt, json, subprocess, sys, time
repo, lo, hi, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
P = lambda s: dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
F = lambda d: d.strftime("%Y-%m-%dT%H:%M:%SZ")
rows = {}
def search(a, b, page):
    for attempt in range(4):
        time.sleep(2.2)
        r = subprocess.run(["gh", "api", "-X", "GET", "search/issues", "-f", f"q=repo:{repo} is:pr created:{F(a)}..{F(b)}",
                            "-f", "per_page=100", "-f", f"page={page}"], capture_output=True, text=True)
        if r.returncode == 0:
            d = json.loads(r.stdout)
            if not d.get("incomplete_results"): return d
        time.sleep(5 * (attempt + 1))
    raise SystemExit("search failed")
def walk(a, b):
    d = search(a, b, 1); total = d.get("total_count", 0)
    if total > 1000 and b - a > dt.timedelta(minutes=2):
        m = a + (b - a) / 2; walk(a, m); walk(m + dt.timedelta(seconds=1), b); return
    pages = [d] + [search(a, b, p) for p in range(2, min(10, (total + 99) // 100) + 1)]
    for pg in pages:
        for it in pg.get("items", []): rows[it["number"]] = (it["user"]["login"], it["created_at"])
walk(P(lo), P(hi))
with open(out, "w") as f:
    for n in sorted(rows): f.write("%d\t%s\t%s\n" % (n, rows[n][0], rows[n][1]))
PY
echo "$(wc -l < "$W/prs.tsv") pull requests" >&2
git fetch -q --no-tags "https://github.com/$REPO.git" "+refs/heads/main:refs/oma/shadow/main"
cut -f1 "$W/prs.tsv" | xargs -n 200 sh -c 'git fetch -q --no-tags "https://github.com/'"$REPO"'.git" $(for n; do printf "+refs/pull/%s/head:refs/oma/shadow/%s " "$n" "$n"; done) || true' _
while IFS=$'\t' read -r n who at; do
  h=$(git rev-parse -q --verify "refs/oma/shadow/$n^{commit}") || continue
  mb=$(git merge-base refs/oma/shadow/main "$h") || continue
  git diff --no-renames --name-only --diff-filter=AM "$mb" "$h" -- proofs statements reductions > "$W/files" || continue
  [ -s "$W/files" ] || continue
  python3 -I - "$n" "$who" "$at" "$h" "$W/files" <<'PY'
import json, subprocess, sys
n, who, at, head, lst = sys.argv[1:6]
files = []
for p in open(lst).read().split():
    r = subprocess.run(["git", "cat-file", "blob", f"{head}:{p}"], capture_output=True)
    if r.returncode: continue
    files.append({"path": p, "content": r.stdout.decode("utf-8", "replace")})
print(json.dumps({"handle": who, "at": at, "pr": int(n), "files": files}))
PY
done < "$W/prs.tsv"
