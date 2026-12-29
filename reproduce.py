#!/usr/bin/env python3
"""Offline checks for Two Sizes Suffice for Hard Offline Caching (v1.0.0).

The default is a small example. See REPRODUCE.md for prerequisites.
No dependency installation, network setup or in-place builds.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parent
SUITES = ("capsule", "capsigma", "amount", "tally", "rays", "pareto", "collar")
MODES = ("demo", "examples", "tests", "sat", "papers", "lean", "all", "integrity")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def integrity():
    """Check the release manifest. Local build products are not release files."""
    manifest = ROOT / "SHA256SUMS"
    require(not manifest.is_symlink(), "unexpected symlink")
    raw = manifest.read_bytes()
    expected = {}
    for line in raw.decode("ascii").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9./_-]+)", line)
        require(m is not None, "invalid manifest line")
        digest, rel = m.groups()
        parts = rel.split("/")
        require(not {"", ".", "..", ".git", ".lake"}.intersection(parts), rel)
        require(rel not in expected and rel != manifest.name, rel)
        dst = ROOT
        for name in parts:
            dst = dst / name
            require(not dst.is_symlink(), f"symlink in {rel}")
        require(dst.is_file() and sha256(dst.read_bytes()).hexdigest() == digest,
                f"missing or changed file: {rel}")
        expected[rel] = digest
    require("reproduce.py" in expected, "incomplete manifest")
    # Refuse stray modules that might shadow the scripts or supply proofs.
    for folder, children, files in os.walk(ROOT):
        base = Path(folder)
        for name in list(children):
            path = base / name
            if path.relative_to(ROOT).as_posix() in (".git", "lean/.lake"):
                children.remove(name)
                continue
            require(not path.is_symlink(), f"symlink: {name}")
        for name in files:
            rel = (base/name).relative_to(ROOT).as_posix()
            if rel in (manifest.name, ".git") or name == ".DS_Store":
                continue
            if name.endswith(".pyc") and base.name == "__pycache__":
                continue
            require(rel in expected, f"extra file: {rel} (use a clean release tree)")
    return dict(files=len(expected), manifest_sha256=sha256(raw).hexdigest())


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def check_step(key, args, dest):
    print(f"Checking {key} ...", file=sys.stderr, flush=True)
    start = monotonic()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    for var in ("PYTHONPATH", "PYTHONHOME", "PYTHONOPTIMIZE"):
        env.pop(var, None)
    proc = subprocess.run([sys.executable, "-B", *map(str, args)], cwd=ROOT,
                          env=env, stdout=subprocess.PIPE)
    seconds = round(monotonic() - start, 3)
    raw = proc.stdout
    suffix = ".txt" if key == "showcase_build" else ".json"
    (dest / (key + suffix)).write_bytes(raw)
    if proc.returncode:
        raise RuntimeError(f"{key} exited {proc.returncode}\n{raw[-1600:].decode('utf8','replace')}")
    if key == "showcase_build":
        lines = raw.decode("ascii").splitlines()
        require(len(lines) == 4 and all(line.endswith(" OK") for line in lines), key)
    else:
        parsed = json.loads(raw)
        require(parsed["result"] == "PASS", key)
        if key == "lean":
            require(parsed["per_module"] == 697 and parsed["fresh_replay"], key)
            require(sum(k.endswith("cross") for k in parsed) == 8, "cross-check count")
        if key.endswith("_lrat"):
            require(parsed["solver"] == "2.1.2", "reference solver is CaDiCaL 2.1.2")
        if key == "tiny":
            print("Two objects:", parsed["optima"]["aggregate"], file=sys.stderr)
        if key == "showcase":
            print("Bills:", {k: v["optimum_bill"] for k, v in parsed["cases"].items()
                             if "optimum_bill" in v}, file=sys.stderr)
    print(f"PASS {key} ({seconds:g} s)", file=sys.stderr, flush=True)
    return key, dict(result="PASS", seconds=seconds, sha256=sha256(raw).hexdigest())


def execute(o, dest):
    start = monotonic()
    began = utc()
    data = integrity()
    print(f"PASS integrity ({data['files']} listed files)", file=sys.stderr, flush=True)
    mode = o.mode
    steps = []
    if mode in ("demo", "examples", "all"):
        steps.append(("tiny", ["verify/tiny.py"]))
    if mode in ("examples", "all"):
        steps.extend([("showcase", ["verify/showcase.py"]),
                      ("showcase_build", ["verify/showcase_build.py"]),
                      ("showcase_test", ["verify/showcase_test.py", "--full"])])
    if mode in ("papers", "all"):
        steps.append(("papers", ["paper/build.py", "--out", dest / "pdf"]))
    if mode in ("tests", "all"):
        for suite in SUITES:
            steps.append((suite + "_test", [f"verify/{suite}_test.py", "--full"]))
    if mode in ("sat", "all"):
        for suite in ("capsule", "amount"):
            steps.append((suite + "_lrat", [f"verify/{suite}_lrat.py", "--full",
                                            "--timeout", "1800"]))
    other = []
    if mode in ("lean", "all"):
        args = ["lean/audit.py", "--jobs", str(o.jobs), "--cross", "--per-module",
                "--out", dest / "lean"]
        if o.packages:
            args.extend(["--packages", o.packages.resolve()])
        other.append(("lean", args))

    def batch(items):
        return dict(check_step(name, argv, dest) for name, argv in items)

    if mode == "all" and o.jobs > 1:
        # Only the Lean audit uses the additional workers. One serial lane runs
        # the independent checks while the proof modules are being processed.
        with ThreadPoolExecutor(max_workers=1) as pool:
            lean = pool.submit(batch, other)
            results = batch(steps)
            results.update(lean.result())
    else:
        results = batch(steps + other)
    require(data == integrity(), "release files changed during verification")
    summary = dict(result="PASS", mode=mode, python=sys.version.split()[0],
                   start_utc=began, end_utc=utc(), seconds=round(monotonic()-start, 3),
                   integrity=data, steps=results)
    (dest / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n",
                                        encoding="utf8")
    print(json.dumps(dict(result="PASS", mode=mode, checks=len(results), **data), indent=2))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=MODES, nargs="?", default="demo")
    p.add_argument("--out", type=Path, help="new or empty results directory outside this tree")
    p.add_argument("--packages", type=Path, help="existing upstream Lake packages directory")
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                   help="Lean workers, each with two threads (default: 1)")
    o = p.parse_args()
    if sys.version_info < (3, 10) or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        p.error("use Python 3.10+ with assertions enabled")
    if o.out:
        dest = o.out.resolve()
        if dest.is_relative_to(ROOT):
            p.error("--out must be outside the release directory")
        dest.mkdir(exist_ok=True, parents=True)
        if any(dest.iterdir()):
            p.error("--out must be empty")
        execute(o, dest)
    else:
        with TemporaryDirectory(prefix="two-sizes-") as name:
            execute(o, Path(name))


if __name__ == "__main__":
    main()
