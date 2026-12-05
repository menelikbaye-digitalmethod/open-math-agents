"""Find older shard artifacts for a cold merger's outstanding rows. Never issues a decision."""
import datetime
import io
import json
import re
import subprocess
import time
import zipfile
from pathlib import Path

# Time for the historical reads of one batch_verdicts.sh pass (every 90 s, in the merger's slow poller), and the least
# time left for starting another read (each read is limited to 8 s).
HISTORICAL_SECONDS = 30
HISTORICAL_RESERVE = 4


def inventory(repo, run, read):
    meta = read(f"runs/{run}")
    if not (str(meta["id"]) == run and meta["path"] == ".github/workflows/batch-check.yml"
            and meta["head_branch"] == "main" and meta["event"] in {"push", "schedule", "workflow_dispatch"}
            and meta["repository"]["full_name"] == repo == (meta["head_repository"] or {}).get("full_name")
            and meta["status"] == "completed"):
        return []
    data = read(f"runs/{run}/artifacts?per_page=100")
    artifacts = data["artifacts"]
    if len(artifacts) != data["total_count"] or len(artifacts) > 100:
        raise ValueError("incomplete batch shard inventory")
    return sorted(a["id"] for a in artifacts if type(a["id"]) is int and a["id"] > 0
                  and not a["expired"] and re.fullmatch(r"bv-[0-9]+", a["name"])
                  and str(a["workflow_run"]["id"]) == run)


def checkpoint_rows(path, repo, floor, runs=None):
    boundary = datetime.datetime.fromtimestamp(floor, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    pending = {run: {} for run in runs} if runs is not None else {}
    base = re.escape(f"https://github.com/{repo}/actions/runs/")
    link = re.compile(base + r"([1-9][0-9]{0,18})#pr-([1-9][0-9]*)-([0-9a-f]{12})")
    for line in path.read_text(errors="replace").splitlines():
        fields = line.split("\t")
        if len(fields) != 8:
            continue
        vid, head, attempt, url, when, conclusion, title, mode = fields
        pr = re.fullmatch(r"batch #([1-9][0-9]*)", title)
        if not pr or not re.fullmatch(r"[0-9a-f]{40}", head):
            continue
        prefix = f"b{pr[1]}-{head[:12]}"
        source = link.fullmatch(url)
        if (mode != "batch" or attempt != "3" or conclusion not in ("success", "failure")
                or not re.fullmatch(prefix + r"(?:-r[1-9][0-9]*)?", vid)
                or not source or (runs is not None and source[1] not in runs)
                or source.groups()[1:] != (pr[1], head[:12])
                or not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", when)
                or when >= boundary):
            continue
        pending.setdefault(source[1], {})[line] = (vid, int(pr[1]), head)
    return pending


def recovery_runs(control):
    try:
        settings = control.read_text(errors="replace").splitlines()
    except (FileNotFoundError, IsADirectoryError):
        return {}
    if not 1 <= len(settings) <= 8:
        return {}
    runs = {}
    for line in settings:
        setting = re.fullmatch(r"([1-9][0-9]{0,18}) ([1-9][0-9]{9})", line.strip())
        if not setting or setting[1] in runs:
            return {}
        runs[setting[1]] = int(setting[2])
    now = time.time()
    return {run: expiry for run, expiry in runs.items() if expiry > now}


def carry_recovery_rows(root, checkpoint, repo):
    """Keep an outstanding archive target when a hold removed it from the live queue."""
    runs = recovery_runs(root / "base/.github/merger-batch-recovery")
    if not runs:
        return
    # The successor sets its own three-hour floor. A selected run can age past it during handover.
    archived = checkpoint_rows(root / "restored-queue.tsv", repo, int(time.time()) + 1, runs)
    targets = [(row, vid, pr, head) for run_rows in archived.values() for row, (vid, pr, head) in run_rows.items()]
    waiting = {(vid, head) for _, vid, _, head in targets}
    if not waiting:
        return
    queue = checkpoint / "queue.tsv"
    terminated = True
    with queue.open(errors="replace") as queued:
        for line in queued:
            terminated = line.endswith("\n")
            fields = line.split("\t", 3)
            if len(fields) == 4 and fields[2] == "3":
                waiting.discard((fields[0], fields[1]))
    if not waiting:
        return
    missing = [(row, vid + ".3", f"pr.{pr}.{head}") for row, vid, pr, head in targets if (vid, head) in waiting]
    receipts = {key for _, run_key, head_key in missing for key in (run_key, head_key)}
    with (checkpoint / "done.list").open() as listed:
        given = receipts.intersection(line.rstrip("\n") for line in listed)
    rows = [row for row, run_key, head_key in missing if run_key not in given and head_key not in given]
    if rows:
        with queue.open("a") as output:
            if not terminated:
                output.write("\n")
            output.writelines(row + "\n" for row in rows)


def historical_sources(root, repo, floor, heads, merges):
    if not (root / "restored-queue.tsv").is_file() or (root / "budget_low").exists():
        return
    runs = recovery_runs(root / "base/.github/merger-batch-recovery")
    if not runs:
        return
    restored = checkpoint_rows(root / "restored-queue.tsv", repo, floor, runs)
    deadline = time.monotonic() + HISTORICAL_SECONDS
    unread_runs = []
    for run in runs:
        pending = {line: vid for line, (vid, pr, head) in restored[run].items()
                   if heads.get(pr) == head and pr in merges and not (root / "done" / f"pr.{pr}.{head}").exists()}
        if not pending:
            continue
        directory = root / "batchv" / "historical" / run
        base = f"https://github.com/{repo}/actions/runs/{run}"
        for cached in sorted(directory.glob("*.jsonl")):
            if cached.stat().st_size:
                yield cached, base, pending
        if all((root / "batch" / vid / "verdict.json").is_file() for vid in pending.values()):
            continue
        unread_runs.append((directory, base, pending, {vid for vid, _, _ in restored[run].values()}, runs[run]))
    yield from fetch_historical_sources(root, repo, unread_runs, deadline)


def last_attempt(marker):
    try:
        return marker.stat().st_mtime
    except FileNotFoundError:
        return 0


def fetch_historical_sources(root, repo, inventory_entries, deadline):
    # Cached output is published before doing any network work. Runs take turns by their last poll, so a missing
    # inventory or slow listing cannot starve its peers. Each pass reads shards until its time is spent: at 4 shards of
    # one run a pass, a cold runner needed about 3 hours for the 7 recovered runs of 64 shards each, and started again
    # from nothing on the next runner, while their saved rows waited (30 Nov: 195 open PRs of 29 Nov, 0 tries an hour).
    for entry in sorted(inventory_entries, key=lambda item: last_attempt(item[0] / "last_poll")):
        if deadline - time.monotonic() < HISTORICAL_RESERVE:
            return
        yield from fetch_historical_run(root, repo, entry, deadline)


def fetch_historical_run(root, repo, entry, deadline):
    directory, base, pending, wanted, expiry = entry
    run = directory.name
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "last_poll").touch()

    def api(endpoint):
        remaining = min(8, deadline - time.monotonic())
        if remaining <= 0 or time.time() >= expiry or (root / "budget_low").exists():
            raise TimeoutError("historical batch read deferred")
        return subprocess.check_output(["bash", "-c", 'gh "$@"', "_", "api", f"repos/{repo}/actions/{endpoint}"],
                                       timeout=remaining)

    listing = directory / "inventory"
    if not listing.exists():
        artifacts = inventory(repo, run, lambda endpoint: json.loads(api(endpoint)))
        if not artifacts:
            return
        tmp = directory / "inventory.tmp"
        tmp.write_text("\n".join(map(str, artifacts)) + "\n")
        tmp.replace(listing)
    # A PR missing from this poll's refs can become mergeable at its original
    # head later. Cache against the frozen handover, then recheck live eligibility.
    unread = [aid for aid in listing.read_text().splitlines() if aid.isdigit() and not (directory / f"{aid}.jsonl").exists()]
    # A deleted artifact must not prevent the remaining shards from being read.

    attempts = {aid: last_attempt(directory / f"{aid}.attempt") for aid in unread}
    ready = sorted((aid for aid in unread if attempts[aid] < time.time() - 600), key=attempts.get)
    for aid in ready:
        if deadline - time.monotonic() < HISTORICAL_RESERVE:
            return
        (directory / f"{aid}.attempt").touch()
        payload = api(f"artifacts/{aid}/zip")
        with zipfile.ZipFile(io.BytesIO(payload)) as archive:
            records = archive.getinfo("verdicts.jsonl")
            if records.file_size > 128 * 1024 * 1024:
                raise ValueError("oversized shard verdict file")
            kept = []
            with archive.open(records) as source:
                for line in source:
                    try:
                        v = json.loads(line)
                        vid = f"b{int(v['pr'])}-{v['head'][:12]}"
                        if v.get("rechecked") is True:
                            vid += f"-r{int(v['t'])}"
                    except (KeyError, TypeError, ValueError):
                        continue
                    if vid in wanted:
                        kept.append(line)
        # Record a successful empty read too. On a failed download the next
        # poll retries it. Only the confirmed records from this run are cached.
        dest = directory / f"{aid}.jsonl"
        tmp = dest.with_suffix(".tmp")
        tmp.write_bytes(b"".join(kept))
        tmp.replace(dest)
        if kept:
            yield dest, base, pending


def recovery_report(checkpoint, refs, repo, floor):
    """Count checkpoint rows still eligible for historical lookup, before checking the original artifacts."""
    heads, merges = {}, set()
    pattern = re.compile(r"([0-9a-f]{40})\trefs/pull/([1-9][0-9]*)/(head|merge)")
    with refs.open() as lines:
        for line in lines:
            ref = pattern.fullmatch(line.rstrip("\n"))
            if ref:
                sha, number, kind = ref.groups()
                if kind == "head":
                    heads[int(number)] = sha
                else:
                    merges.add(int(number))
    if not heads:
        raise ValueError("no pull request head refs in the supplied listing")
    with (checkpoint / "done.list").open() as lines:
        done = {line.rstrip("\n") for line in lines}
    counts = []
    for run, rows in checkpoint_rows(checkpoint / "queue.tsv", repo, floor).items():
        eligible = accepted = 0
        for row, (vid, pr, head) in rows.items():
            if (heads.get(pr) != head or pr not in merges or vid + ".3" in done or f"pr.{pr}.{head}" in done):
                continue
            eligible += 1
            accepted += row.split("\t")[5] == "success"
        counts.append((run, len(rows), eligible, accepted))
    return sorted(counts, key=lambda item: (-item[2], int(item[0])))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Inspect and preserve historical batch targets in a local checkpoint.")
    parser.add_argument("checkpoint", type=Path, help="directory containing queue.tsv and done.list from the same commit")
    parser.add_argument("--repo", required=True, help="owner/repository from the original Actions links")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--refs", type=Path, help="git ls-remote listing of refs/pull/*/head and refs/pull/*/merge")
    action.add_argument("--carry-from", type=Path, help="merger directory with the previously restored queue")
    parser.add_argument("--floor", type=int, help="Unix timestamp below which a verdict needs recovery for the report")
    args = parser.parse_args()
    if args.refs is not None and args.floor is None:
        parser.error("--refs requires --floor")
    try:
        if args.carry_from is not None:
            carry_recovery_rows(args.carry_from, args.checkpoint, args.repo)
        else:
            rows = recovery_report(args.checkpoint, args.refs, args.repo, args.floor)
            print("run", "checkpoint_rows", "eligible_rows", "accepted_rows", sep="\t")
            for row in rows:
                print(*row, sep="\t")
    except (OSError, ValueError, OverflowError) as error:
        parser.error(str(error))
