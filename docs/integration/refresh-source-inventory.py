#!/usr/bin/env python3
"""Inventory branch source differences; blob equality is not semantic equivalence.

Run from the repository root after fetching all origin branches. This command is
read-only with respect to Git and writes only source-inventory.md beside itself.
"""
from collections import Counter, defaultdict
from pathlib import Path
import subprocess


def git(*args):
    return subprocess.check_output(["git", *args]).decode("utf-8")


def tree(revision):
    result = {}
    for entry in git("ls-tree", "-r", "-z", revision, "--", "src").split("\0"):
        if entry:
            metadata, path = entry.split("\t", 1)
            result[path] = metadata.split()[2]
    return result


def main():
    revision = git("rev-parse", "HEAD").strip()
    current = tree(revision)
    refs = [ref for ref in git("for-each-ref", "--format=%(refname:short)",
                              "refs/remotes/origin").splitlines()
            if ref not in ("origin/main", "origin/HEAD")]
    if not refs:
        raise RuntimeError("No non-main origin branches found; fetch the branch heads first")
    rows = []
    missing = defaultdict(list)
    for number, ref in enumerate(refs, 1):
        base = git("merge-base", revision, ref).strip()
        branch = tree(ref)
        counts = Counter()
        paths = git("diff", "--name-only", "-z", base, ref, "--", "src").split("\0")
        for path in filter(None, paths):
            if path not in branch:
                counts["removed"] += 1
            elif path not in current:
                counts["absent"] += 1
                missing[path].append(number)
            elif branch[path] == current[path]:
                counts["identical"] += 1
            else:
                counts["different"] += 1
        rows.append((number, ref, git("rev-parse", "--short", ref).strip(), counts))
    lines = ["# Source integration inventory", "",
             f"Compared main `{revision}` against all {len(refs)} fetched non-main origin branches.", "",
             "Regenerate from the repository root with `python3 docs/integration/refresh-source-inventory.py` after fetching origin.", "",
             "This is a structural inventory, not a semantic completion claim. For each branch, only `src/` paths changed from its merge base with main are counted. Identical blobs need no content transfer; different blobs can include deliberate main fixes or partial ports. An absent filename may have been implemented elsewhere and requires a documented mapping. Upstream deletions also require review. Tests, packaging and documentation require separate review.", "",
             "| ID | Branch | Head | Identical | Different | Absent from main | Removed upstream |",
             "|---:|---|---|---:|---:|---:|---:|"]
    for number, ref, sha, counts in rows:
        lines.append(f"| {number} | `{ref}` | `{sha}` | {counts['identical']} | {counts['different']} | {counts['absent']} | {counts['removed']} |")
    lines += ["", "## Source paths absent from main", "",
              "Branch IDs refer to the table above. These are review candidates, not instructions to copy files wholesale.", "",
              "| Source path | Branch IDs |", "|---|---|"]
    for path, numbers in sorted(missing.items()):
        lines.append(f"| `{path}` | {', '.join(map(str, numbers))} |")
    Path(__file__).with_name("source-inventory.md").write_text("\n".join(lines) + "\n")
    print(f"branches={len(refs)} absent_source_paths={len(missing)}")


if __name__ == "__main__":
    main()
