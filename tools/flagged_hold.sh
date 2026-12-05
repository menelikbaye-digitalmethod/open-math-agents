# Sourced by tools/verdict_one.sh, tools/merger_loop.sh and tools/backlog_pass.sh (trusted code; never PR content).
# flagged_hold <id> <main checkout>...: succeeds, printing "held: statement <id> is flagged", when <id> is a key of the
# "flagged" map of content/open_review.json (or content/community_review.json) on main and main has no proofs/<id>.lean
# yet. Such a proof gets no verdict, comment, close or merge from the merger (like tools/merger_hold.txt) until the flag
# is resolved (the id leaves "flagged") or a person merges a proof by hand. Statements, reductions and replacements of a
# proof already on main are never held. Everything is read from the commit HEAD of the first checkout given that is a
# readable git repository (main as the merger last pulled it, not the worktree, which can hold the checked file), or
# from its files when it has no git; a pull request's own copy of these files is never read. No API call.
# Workers on the same Actions runner can reuse the flagged keys of an immutable
# review blob. JSON-encoded keys keep a newline inside a key on a single line.
flagged_in_review_blob() {
  local dir=$1 blob=$2 id=$3 cache index tmp status
  if [[ -n ${RUNNER_TEMP:-} ]]; then
    cache="$RUNNER_TEMP/oma-flagged-keys"; index="$cache/$blob"
    if [[ ! -f $index ]] && mkdir -p "$cache" 2>/dev/null && tmp=$(mktemp "$index.tmp.XXXXXXXX" 2>/dev/null); then
      if (set -o pipefail; git -C "$dir" cat-file blob "$blob" | jq -c '(.flagged // {}) | objects | keys_unsorted[]') > "$tmp" 2>/dev/null; then
        mv -f "$tmp" "$index" 2>/dev/null || true
      fi
      rm -f "$tmp" 2>/dev/null || true
    fi
    if [[ -f $index && -r $index ]]; then
      LC_ALL=C grep -Fxq -- "\"$id\"" "$index" 2>/dev/null && return 0
      status=$?; [[ $status == 1 ]] && return 1
    fi
  fi
  (set -o pipefail; git -C "$dir" cat-file blob "$blob" |
    jq -e --arg id "$id" '(.flagged // {}) | type == "object" and has($id)') >/dev/null 2>&1
}

flagged_hold() {
  local id=$1 dir src revision blob
  shift
  [[ $id =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  for dir in "$@"; do
    [[ -n $dir && -d $dir ]] || continue
    if revision=$(git -C "$dir" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null); then
      # an unreadable review file (a gc or reset running in that checkout) means: ask the next checkout
      git -C "$dir" cat-file -e "$revision:content/open_review.json" 2>/dev/null || continue
      git -C "$dir" cat-file -e "$revision:proofs/$id.lean" 2>/dev/null && return 1   # proved on main: nothing to hold
      for src in content/open_review.json content/community_review.json; do
        blob=$(git -C "$dir" rev-parse --verify "$revision:$src" 2>/dev/null) || continue
        if flagged_in_review_blob "$dir" "$blob" "$id"; then
          echo "held: statement $id is flagged ($src on main)"; return 0
        fi
      done
      return 1
    fi
    if [[ -e $dir/content/open_review.json ]]; then
      [[ -e $dir/proofs/$id.lean ]] && return 1
      for src in content/open_review.json content/community_review.json; do
        [[ -r $dir/$src ]] || continue
        if jq -e --arg id "$id" '(.flagged // {}) | type == "object" and has($id)' "$dir/$src" >/dev/null 2>&1; then
          echo "held: statement $id is flagged ($src on main)"; return 0
        fi
      done
      return 1
    fi
  done
  return 1
}

# Skipping repeated identical holds (merger_loop.sh, merger_pick.sh). A held run is not marked done, so every scan and
# batch pass queued it again and spent a slot on the same hold (1 Dec: 218 holds of 67 runs in 20 minutes, while 54 of
# 54 slots were busy). After a hold, flaghold_note saves in flaghold/<pr>.<head>.ctx what that hold depended on: the
# blobs of content/open_review.json and content/community_review.json and of proofs/<id>.lean (or "-") on main. The
# dispatcher drops a queued run of that PR and head (flaghold_skip_set) while the hold would recur: the proof blob is
# the same and either both review files are the same blobs or (they changed) the id is still a key of "flagged" in one
# of them, exactly flagged_hold's test; for at most OMA_FLAGHOLD_RECHECK seconds (6 h) after the hold. A skipped run is
# not marked done either, so the scans find it again as before. A lifted flag, a proof of the id on main, unreadable
# review files or a new head make it eligible at once: verdict() then decides it exactly as without these lines.
# Only skips: never a verdict, merge, credit or comment.

# the keys of "flagged" that can be ids, one per line (a key with any other character can never equal one)
FLAGHOLD_KEYS='(.flagged // {}) | if type == "object" then keys[] | select(test("^[A-Za-z0-9_.'"'"'-]+$")) else empty end'

# flaghold_context <checkout> <id>: "<open_review blob> <community_review blob|-> <proofs/<id>.lean blob|->" read from
# the tree of the checkout's HEAD (object ids only: no blob is read). Fails when open_review.json is not on main.
flaghold_context() {
  local c or cr pf
  [[ $2 =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  c=$(git -C "$1" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null) || return 1
  or=$(git -C "$1" rev-parse -q --verify "$c:content/open_review.json" 2>/dev/null) || return 1
  cr=$(git -C "$1" rev-parse -q --verify "$c:content/community_review.json" 2>/dev/null) || cr=-
  pf=$(git -C "$1" rev-parse -q --verify "$c:proofs/$2.lean" 2>/dev/null) || pf=-
  printf '%s %s %s\n' "$or" "$cr" "$pf"
}

# flaghold_note <root> <pr> <head> <id>: after a flagged-statement hold, saves flaghold/<pr>.<head>.ctx as
# "v1 <pr> <head> <id> <context> <unix time>", only if flagged_hold holds <id> on <root>/base right now and the context
# is the same before and after that check (main did not move under it). Anything else saves nothing: no skip.
flaghold_note() {
  local root=$1 pr=$2 head=$3 id=$4 before after f
  [[ $pr =~ ^[1-9][0-9]{0,8}$ && $head =~ ^[0-9a-f]{40}$ && $id =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  f="$root/flaghold/$pr.$head.ctx"
  rm -f -- "$f"
  before=$(flaghold_context "$root/base" "$id") || return 1
  flagged_hold "$id" "$root/base" >/dev/null || return 1
  after=$(flaghold_context "$root/base" "$id") || return 1
  [[ $before == "$after" ]] || return 1
  mkdir -p "$root/flaghold" &&
    printf 'v1 %s %s %s %s %s\n' "$pr" "$head" "$id" "$after" "${EPOCHSECONDS:-$(date -u +%s)}" > "$f.tmp" &&
    mv -f -- "$f.tmp" "$f"
}

# flaghold_skip_set <root> <now>: one "<pr>.<head>" line per saved hold that still applies on main (<root>/base HEAD):
# same proofs/<id>.lean blob (or still none), and the same review-file blobs or the id still flagged in one of them
# (keys read once per pair of blobs, cached in flaghold/.flagged.<blobs>); younger than OMA_FLAGHOLD_RECHECK seconds;
# no verdict for the head (done/pr.<pr>.<head>). Malformed or foreign records are ignored. Prints nothing on any doubt.
flaghold_skip_set() {
  local root=$1 now=$2 dir="$1/flaghold" base="$1/base" c or cr max=${OMA_FLAGHOLD_RECHECK:-21600} key
  [[ $now =~ ^[1-9][0-9]{9}$ ]] || return 0
  [[ $max =~ ^[0-9]{1,6}$ ]] || max=21600
  compgen -G "$dir/*.ctx" >/dev/null || return 0
  c=$(git -C "$base" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null) || return 0
  or=$(git -C "$base" rev-parse -q --verify "$c:content/open_review.json" 2>/dev/null) || return 0
  cr=$(git -C "$base" rev-parse -q --verify "$c:content/community_review.json" 2>/dev/null) || cr=-
  find "$dir" -maxdepth 1 -type f -name '*.ctx' -exec awk '
    FNR == 1 && NF == 8 && $1 == "v1" && $2 ~ /^[1-9][0-9]*$/ && length($2) <= 9 && $3 ~ /^[0-9a-f]+$/ &&
      length($3) == 40 && $4 ~ /^[A-Za-z0-9_.'"'"'-]+$/ && $8 ~ /^[1-9][0-9]*$/ &&
      substr(FILENAME, length(FILENAME) - length($2 "." $3 ".ctx")) == "/" $2 "." $3 ".ctx"' {} + > "$dir/.skip.ctx" ||
    return 0
  [[ -s "$dir/.skip.ctx" ]] || return 0
  # proofs/<id>.lean on main for every saved id, from one tree listing (no blob read)
  awk '{print "proofs/" $4 ".lean"}' "$dir/.skip.ctx" | sort -u > "$dir/.skip.paths" || return 0
  xargs -r -d '\n' git -C "$base" --literal-pathspecs ls-tree "$c" -- < "$dir/.skip.paths" > "$dir/.skip.tree" ||
    return 0
  # the ids flagged on main now, when a review file differs from a saved hold's (flagged_hold's test, per id)
  local flagged="$dir/.flagged.$or.$cr"
  if [[ ! -e $flagged ]] && awk -v open_blob="$or" -v community_blob="$cr" \
      '$5 != open_blob || $6 != community_blob {found = 1} END {exit !found}' "$dir/.skip.ctx"; then
    rm -f -- "$dir"/.flagged.*
    { git -C "$base" cat-file blob "$or" | jq -r "$FLAGHOLD_KEYS" &&
      { [[ $cr == - ]] || git -C "$base" cat-file blob "$cr" | jq -r "$FLAGHOLD_KEYS"; }; } > "$flagged.tmp" 2>/dev/null &&
      mv -f -- "$flagged.tmp" "$flagged" || rm -f -- "$flagged.tmp"
  fi
  awk -v open_blob="$or" -v community_blob="$cr" -v now="$now" -v max="$max" -v T="$dir/.skip.tree" -v F="$flagged" '
    BEGIN { while ((getline line < T) > 0) { split(line, a, "\t"); split(a[1], m, " "); oid[a[2]] = m[3] }
            while ((getline line < F) > 0) held[line] = 1 }
    { pf = (("proofs/" $4 ".lean") in oid) ? oid["proofs/" $4 ".lean"] : "-"
      same = ($5 == open_blob && $6 == community_blob)
      if ((same || ($4 in held)) && $7 == pf && now - $8 >= 0 && now - $8 < max) print $2 "." $3 }' "$dir/.skip.ctx" |
    while IFS= read -r key; do [[ -e "$root/done/pr.$key" ]] || printf '%s\n' "$key"; done
}
