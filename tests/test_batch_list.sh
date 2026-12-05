#!/usr/bin/env bash
# tools/batch_lib.sh list_open_batches against a stub of GitHub's search (inline below): GitHub's
# search returns at most 1,000 results per query, so every open batch is listed only through created:>= windows. Checks:
# all of 2,600 listed, oldest first, once each; pull requests whose title only mentions [batch] left out; batches
# closed while the list is read do not make it skip others; same-second openings across a window edge; a failing
# request retried; a request that keeps failing, an incomplete search, or over 100 openings in one second: return 1
# and an empty file. Run: bash tests/test_batch_list.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0
mkdir -p "$T/bin"
cat > "$T/stub.py" <<'PY'
import json, os, sys, re
# argv: the gh arguments. State in $STUB_DIR: prs.json ([{number, title, login, created_at, open}]), calls (count),
# fail_at (call numbers that fail, comma-separated), incomplete_at, close_after (call n: close numbers listed in close.json)
d = os.environ["STUB_DIR"]; args = sys.argv[1:]
q = args[args.index("-f") + 1] if "-f" in args else ""
fields = {}
for i, a in enumerate(args):
    if a == "-f": k, v = args[i + 1].split("=", 1); fields[k] = v
calls = int(open(f"{d}/calls").read() or 0) + 1 if os.path.exists(f"{d}/calls") else 1
open(f"{d}/calls", "w").write(str(calls))
def nums(name):
    p = f"{d}/{name}"
    return {int(x) for x in open(p).read().split(",") if x.strip()} if os.path.exists(p) else set()
if calls in nums("fail_at"):
    print("HTTP 502: Server Error", file=sys.stderr); sys.exit(1)
prs = json.load(open(f"{d}/prs.json"))
if os.path.exists(f"{d}/close.json"):
    c = json.load(open(f"{d}/close.json"))
    for n in c.get(str(calls), []):
        for p in prs:
            if p["number"] == n: p["open"] = False
    json.dump(prs, open(f"{d}/prs.json", "w"))
if os.path.exists(f"{d}/reopen.json"):
    for n in json.load(open(f"{d}/reopen.json")).get(str(calls), []):
        for p in prs:
            if p["number"] == n: p["open"] = True
    json.dump(prs, open(f"{d}/prs.json", "w"))
m = re.search(r"created:>=(\S+)", fields["q"]); since = m.group(1) if m else ""
m = re.search(r"updated:>=(\S+)", fields["q"]); usince = m.group(1) if m else ""
sort = fields.get("sort"); assert sort in ("created", "updated") and fields.get("order") == "asc", fields
assert sort == "updated" or fields.get("page") == "1", fields   # the windows: page 1 only
# ties in the opening time: GitHub promises no order between them (here: highest number first)
items = sorted([p for p in prs if p["open"] and "[batch]" in p["title"].lower() and p["created_at"] >= since
                and p.get("updated_at", "2026-01-01T00:00:00Z") >= usince],
               key=lambda p: (p.get("updated_at", "") if sort == "updated" else p["created_at"], -p["number"]))
per = int(fields.get("per_page", "30")); page = int(fields.get("page", "1"))
if (page - 1) * per >= 1000:
    print("HTTP 422: Cannot access beyond the first 1000 results", file=sys.stderr); sys.exit(1)
items = items[(page - 1) * per: page * per]
out = {"total_count": len(items), "incomplete_results": calls in nums("incomplete_at"),
       "items": [{"number": p["number"], "title": p["title"], "user": {"login": p["login"]}, "created_at": p["created_at"], "body": p.get("body"),
                 "updated_at": p.get("updated_at", "2026-01-01T00:00:00Z")} for p in items]}
open(f"{d}/out.json", "w").write(json.dumps(out))
PY
cat > "$T/bin/gh" <<EOF
#!/usr/bin/env bash
python3 -I "$T/stub.py" "\$@" || exit 1
jq -r "\${!#}" "\$STUB_DIR/out.json"
EOF
chmod +x "$T/bin/gh"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"

mkprs() {  # $1 count; openings every 7 s from 2026-12-01T00:00:00Z, three per second at every 250th; every 13th not a batch title
  export STUB_DIR="$T/s$RANDOM"; mkdir -p "$STUB_DIR"
  python3 -I - "$1" "$STUB_DIR/prs.json" <<'PY'
import json, sys, datetime
n = int(sys.argv[1]); out = []; t0 = datetime.datetime(2026, 12, 1, tzinfo=datetime.timezone.utc); s = 0
for i in range(n):
    if i % 250 not in (1, 2): s += 7
    ts = (t0 + datetime.timedelta(seconds=s)).strftime("%Y-%m-%dT%H:%M:%SZ")
    title = "fix: mention [batch] here" if i % 13 == 5 else f"[batch] 3 files from @u{i % 17}"
    # a file table (tools/oma.sh) in most descriptions, none in every 7th, and a line that only looks like one
    body = None if i % 7 == 3 else (f"Agent: x\n\n| File | Problem | Lease |\n|---|---|---|\n| `proofs/p{i}a.lean` | u | none |\n"
                                    f"| `proofs/p{i}b.lean` | u | none |\n| `proofs/p{i}a.lean` | u | none |\nsee `proofs/not{i}.lean` |")
    out.append({"number": 100000 + i, "title": title, "login": f"u{i % 17}", "created_at": ts, "open": True, "body": body})
json.dump(out, open(sys.argv[2], "w"))
PY
}
now() { date -u +%Y-%m-%dT%H:%M:%SZ; }
expect_all() {  # $1 file: the open batches of prs.json, in order, once each
  jq -r '[.[] | select(.open and (.title | test("^\\s*\\[batch\\]"; "i")))] | sort_by(.created_at, .number) | .[] | "\(.number) \(.login) \(.created_at)"' \
    "$STUB_DIR/prs.json" > "$T/want"
  cmp -s <(sort "$1") <(sort "$T/want") || { fail "$2: not the open batches ($(wc -l < "$1") listed, $(wc -l < "$T/want") open)"; return; }
  [[ $(awk '{print $3}' "$1" | sort -c 2>&1) == "" ]] || fail "$2: not oldest first"
  [[ $(awk '{print $1}' "$1" | sort | uniq -d | wc -l) == 0 ]] || fail "$2: a batch listed twice"
}

# 1. 2,600 pull requests (over 2,000 batches): all listed, across the 1,000-result limit
mkprs 2600
list_open_batches "$T/q1" 2> "$T/e1" || fail "complete list returned 1: $(cat "$T/e1")"
expect_all "$T/q1" "2,600"
(( $(wc -l < "$T/q1") > 1000 )) || fail "listed only $(wc -l < "$T/q1")"
grep -q '^1000[0-9][0-9] ' "$T/q1" || fail "first batches missing"
# the files each description lists, once each: two for a batch with a table, none for one without (or for a non-batch)
jq -r '.[] | select(.open and (.title | test("^\\s*\\[batch\\]"; "i")) and .body != null) | .number as $n | "\($n)\tproofs/p\($n - 100000)a.lean", "\($n)\tproofs/p\($n - 100000)b.lean"' \
  "$STUB_DIR/prs.json" | sort > "$T/wantp"
cmp -s <(sort "$T/q1.paths") "$T/wantp" || fail "listed files: $(sort "$T/q1.paths" | diff - "$T/wantp" | head -5)"

# 2. batches closed while the list is read (between requests 3 and 4, and 10): none of the others is skipped
mkprs 2600
jq -n '{"4": [100150, 100151, 100152, 100400, 100401], "10": [101500]}' > "$STUB_DIR/close.json"
# and #100003 (closed when its window was read) reopened at call 6, behind the window: found at the end
jq --arg u "$(now)" '[.[] | if .number == 100003 then .open = false | .updated_at = $u else . end]' "$STUB_DIR/prs.json" > "$T/p" && mv "$T/p" "$STUB_DIR/prs.json"
jq -n '{"6": [100003]}' > "$STUB_DIR/reopen.json"
list_open_batches "$T/q2" 2> "$T/e2" || fail "closing batches: returned 1: $(cat "$T/e2")"
grep -v -E '^(100150|100151|100152|100400|100401|101500) ' "$T/q2" > "$T/q2b"
jq '[.[] | if (.number | IN(100150, 100151, 100152, 100400, 100401, 101500)) then .open = false else . end]' "$STUB_DIR/prs.json" > "$T/p" && mv "$T/p" "$STUB_DIR/prs.json"
expect_all "$T/q2b" "closing"
grep -q '^100003 ' "$T/q2" || fail "a batch reopened behind the window was not listed"
[[ $(awk '{print $3}' "$T/q2" | sort -c 2>&1) == "" ]] || fail "a batch found at the end is not in its place"

# 2c. over 100 batches updated while the list is read, one of them closed during that read, and an old one reopened:
#     the reopened one found, none of the others skipped
mkprs 250
python3 -I - "$STUB_DIR/prs.json" <<'EOU'
import json, sys, datetime
p = json.load(open(sys.argv[1])); t = datetime.datetime.now(datetime.timezone.utc)
for i, x in enumerate(p):
    x["updated_at"] = (t + datetime.timedelta(seconds=i)).strftime("%Y-%m-%dT%H:%M:%SZ")
    if x["number"] == 100002: x["open"] = False; x["updated_at"] = (t + datetime.timedelta(seconds=400)).strftime("%Y-%m-%dT%H:%M:%SZ")
json.dump(p, open(sys.argv[1], "w"))
EOU
jq -n '{"5": [100001]}' > "$STUB_DIR/close.json"; jq -n '{"2": [100002]}' > "$STUB_DIR/reopen.json"
list_open_batches "$T/q2c" 2> "$T/e2c" || fail "updated during the read: returned 1: $(cat "$T/e2c")"
grep -v '^100001 ' "$T/q2c" > "$T/q2cb"; expect_all "$T/q2cb" "updated during the read"
grep -q '^100002 ' "$T/q2c" || fail "updated during the read: the reopened batch is missing"

# 3. a request failing twice is retried: still complete
mkprs 1200
echo "2,3" > "$STUB_DIR/fail_at"
list_open_batches "$T/q3" 2> "$T/e3" || fail "retried request: returned 1: $(cat "$T/e3")"
expect_all "$T/q3" "retry"

# 4. a request failing every try: 1, and nothing kept
mkprs 1200
echo "3,4,5,6" > "$STUB_DIR/fail_at"
if list_open_batches "$T/q4" 2> "$T/e4"; then fail "a failing search returned 0"; fi
grep -q "list not complete" "$T/e4" || fail "no message: $(cat "$T/e4")"
[[ ! -s $T/q4 && ! -s $T/q4.paths ]] || fail "a failed list kept $(wc -l < "$T/q4") batches or their files"
# ... also when the read of the updated batches (the last request of a complete list) fails
mkprs 1200
list_open_batches "$T/q4w" 2> /dev/null || fail "1,200: returned 1"
k=$(cat "$STUB_DIR/calls"); rm -f "$STUB_DIR/calls"
echo "$k,$(( k + 1 )),$(( k + 2 )),$(( k + 3 ))" > "$STUB_DIR/fail_at"
if list_open_batches "$T/q4u" 2> "$T/e4u"; then fail "a failing read of the updated returned 0"; fi
[[ ! -s $T/q4u ]] || fail "a failed read of the updated kept $(wc -l < "$T/q4u") batches"

# 4b. a failure right after a page that ends inside a second shared with the next page: nothing kept
mkprs 400
python3 -I - "$STUB_DIR/prs.json" <<'EOP'
import json, sys
p = json.load(open(sys.argv[1]))
for i, x in enumerate(p):
    n = x["number"]
    if 100095 <= n <= 100105: x["created_at"] = "2026-12-01T05:00:00Z"; x["title"] = "[batch] tie"
    else: x["created_at"] = f"2026-12-01T{'04' if n < 100095 else '06'}:{(i // 60) % 60:02d}:{i % 60:02d}Z"
json.dump(p, open(sys.argv[1], "w"))
EOP
echo "2,3,4,5" > "$STUB_DIR/fail_at"
if list_open_batches "$T/q4b" 2> "$T/e4b"; then fail "tie: a failing search returned 0"; fi
[[ ! -s $T/q4b ]] || fail "tie: a failed list kept $(wc -l < "$T/q4b") batches"

# 5. an incomplete search is retried like a failure
mkprs 300
echo "1" > "$STUB_DIR/incomplete_at"
list_open_batches "$T/q5" 2> "$T/e5" || fail "incomplete then complete: returned 1: $(cat "$T/e5")"
expect_all "$T/q5" "incomplete"

# 6. over 100 openings in one second: 1, not a loop
export STUB_DIR="$T/s6"; mkdir -p "$STUB_DIR"
jq -n '[range(0; 150) | {number: (200000 + .), title: "[batch] x", login: "a", created_at: "2026-12-01T00:00:00Z", open: true}]' > "$STUB_DIR/prs.json"
if timeout 60 bash -c "source '$here/tools/batch_lib.sh'; list_open_batches '$T/q6'" 2> "$T/e6"; then fail "same-second flood returned 0"; fi
grep -q "opened at" "$T/e6" || fail "same-second flood: $(cat "$T/e6")"

# 7. none open, and fewer than a page
mkprs 0
list_open_batches "$T/q7" 2> "$T/e7" && [[ ! -s $T/q7 ]] || fail "empty: $(cat "$T/e7")"
mkprs 40
list_open_batches "$T/q8" 2> "$T/e8" || fail "short: $(cat "$T/e8")"; expect_all "$T/q8" "short"
[[ $(cat "$STUB_DIR/calls") == 2 ]] || fail "a short page needed $(cat "$STUB_DIR/calls") requests (one window, one read of the updated)"

(( FAILS == 0 )) && echo "PASS: tests/test_batch_list.sh" || { echo "$FAILS failure(s)"; exit 1; }
