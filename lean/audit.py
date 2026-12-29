#!/usr/bin/env python3
"""Rebuild the Lean development from source. Python 3.10+.

Use from a copy with the pinned Lake dependency checkouts available. Only
their upstream libraries are reused. The project is copied without oleans,
built into a temporary tree, then replayed. No network operation or downloads.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import subprocess
import sys

BASE = Path(__file__).resolve().parent
ALLOWED = {"propext","Quot.sound","Classical.choice"}
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
PROBES = ("Probe.lean", "Signatures.lean", "CapsulePrint.lean", "AmountPrint.lean",
          "TallyPrint.lean", "BitPrint.lean", "RelayPrint.lean", "RaysPrint.lean",
          "BinaryPrint.lean", "CollarPrint.lean")
CROSS = ("capsulecross", "amountcross", "tallycross", "bitcross", "relaycross",
         "rayscross", "binarycross", "collarcross")
FLAGS = ["-j", "2", "-DwarningAsError=true"]
REQUIRED = (
    "Amount.Cert.combine", "Amount.Exact.amounts", "Amount.Exact.cache_top",
    "Amount.Exact.count_path", "Amount.Exact.counts", "Amount.Exact.odd", "Amount.Exact.offset",
    "Amount.Exact.parity", "Amount.Exact.payments", "Amount.Exact.threshold",
    "Amount.Output.bounded", "Amount.Output.odd", "Amount.Output.prescribed",
    "Amount.SourcePlan.place", "Amount.allowed.add", "Amount.another", "Amount.basic",
    "Amount.boundary", "Amount.choice", "Amount.common_eq", "Amount.complete",
    "Amount.consecutive_values", "Amount.constant", "Amount.count_formula",
    "Amount.family.build", "Amount.finish_loses", "Amount.fixed", "Amount.listed",
    "Amount.necessary", "Amount.packet", "Amount.reduction", "Amount.residue", "Amount.single",
    "Amount.tail_size", "Amount.take_free", "Amount.verified", "Binary.all_six",
    "Binary.all_strings", "Binary.automatic", "Binary.bit12", "Binary.checked",
    "Binary.clipped", "Binary.closed", "Binary.complete", "Binary.criterion",
    "Binary.decode_iff", "Binary.equal_flatten", "Binary.exact_compress", "Binary.exact_size",
    "Binary.faithful", "Binary.fast_flatten", "Binary.fault12", "Binary.four", "Binary.inverse",
    "Binary.lift_code", "Binary.log_term", "Binary.member", "Binary.one_two",
    "Binary.ordered_write", "Binary.preserves", "Binary.printed", "Binary.readback",
    "Binary.reduced", "Binary.roundtrip", "Binary.same_write", "Binary.small", "Binary.solve",
    "Binary.sorted", "Binary.tail_correct", "Binary.tail_exact", "Binary.tail_iff",
    "Binary.tested", "Binary.unary_binary", "Capsule.Block.Plan.witness",
    "Capsule.Board.places", "Capsule.Board.possible", "Capsule.CNF.near",
    "Capsule.CNF.original", "Capsule.CNF.promise", "Capsule.Mix.conflict", "Capsule.area",
    "Capsule.binary_cache", "Capsule.complete", "Capsule.create", "Capsule.filter_drop",
    "Capsule.plan", "Capsule.planted", "Capsule.select", "Capsule.shape", "Capsule.sound",
    "Capsule.tested.tells", "Collar.Print.letters", "Collar.Print.places_sum",
    "Collar.Print.shown", "Collar.Print.simple", "Collar.Print.uniform",
    "Collar.Small.binary_fast", "Collar.Small.charge", "Collar.Small.compile",
    "Collar.Small.correct", "Collar.Small.decide_cost", "Collar.Small.gate", "Collar.Small.one",
    "Collar.Small.optimal", "Collar.Small.placed", "Collar.Small.quick", "Collar.Small.run",
    "Collar.Small.short", "Collar.Small.unary_fast", "Collar.accepted", "Collar.apply_check",
    "Collar.arranged", "Collar.avoids", "Collar.bill", "Collar.binary_member",
    "Collar.boundary", "Collar.complete", "Collar.count", "Collar.decode", "Collar.dimensions",
    "Collar.earned", "Collar.equivalent", "Collar.execute", "Collar.fast", "Collar.few",
    "Collar.from_machine", "Collar.gap", "Collar.graph", "Collar.guard", "Collar.iff_valid",
    "Collar.large_gain", "Collar.layout", "Collar.measured", "Collar.member", "Collar.middle",
    "Collar.none_marked", "Collar.outputs", "Collar.printed", "Collar.project",
    "Collar.regular_mem", "Collar.release", "Collar.roundtrip", "Collar.separate",
    "Collar.spaced", "Collar.test_table", "Collar.two", "Collar.usual", "Collar.word",
    "Gap.accepts_spec", "Gap.coin_iff", "Gap.demo_gap", "Gap.minimum", "Gap.realize",
    "Gap.smallest_eq", "Input.Twice.represent", "Line.Word.cost_spectrum",
    "Line.Word.path_spectrum", "Line.Word.spectrum", "Mist.Blend.cover", "Mist.Blend.unique",
    "Mist.borrow", "Mist.both", "Mist.direction", "Mist.legal", "Mist.one_piece",
    "Mist.optimum", "Mist.piece_sum", "Mist.pin.close", "Mist.profile", "Mist.proved",
    "Mist.read", "Mist.relax", "Mist.rigid_sum", "Mist.unit12", "Pledge.Good.join",
    "Pledge.all_six", "Pledge.charged", "Pledge.check_good", "Pledge.chosen", "Pledge.combine",
    "Pledge.complete", "Pledge.decoded", "Pledge.exact_loss", "Pledge.executable",
    "Pledge.four", "Pledge.gate_good", "Pledge.layout_iff", "Pledge.member", "Pledge.merged",
    "Pledge.one_two", "Pledge.prepare", "Pledge.recovered", "Pledge.rooms_complete",
    "Pledge.rooms_iff", "Pledge.schedule", "Pledge.stable", "Pledge.supplied", "Pledge.tables",
    "Pledge.three_print", "Pledge.uniform", "Pledge.unit12", "Pledge.written",
    "Poly.Check.accepts_iff", "Poly.Counter.Device.real_iff", "Poly.Counter.accepts_iff",
    "Poly.Counter.canonical", "Poly.Counter.clean", "Poly.Counter.clip_val",
    "Poly.Counter.deterministic", "Poly.Counter.from_init", "Poly.Counter.full",
    "Poly.Counter.guess_reach", "Poly.Counter.interpret", "Poly.Counter.local_form",
    "Poly.Counter.local_to_tm", "Poly.Counter.np_complete", "Poly.Counter.np_complete12",
    "Poly.Counter.one_two", "Poly.Counter.printer_time", "Poly.Counter.real.permit",
    "Poly.Counter.sound", "Poly.Counter.strict", "Poly.Counter.unique_end",
    "Poly.Counter.verified", "Poly.Counter.witness", "Poly.Counter.writeRun", "Poly.Easy.power",
    "Poly.Grid.exact_check", "Poly.LocalNP.hard", "Poly.Matrix.budget", "Poly.Matrix.forced",
    "Poly.Matrix.guardBudget", "Poly.Matrix.net", "Poly.Matrix.optional",
    "Poly.Matrix.translate", "Poly.Program.time", "Poly.TM.accepts_iff", "Poly.TM.hardness",
    "Poly.TM.hardness12", "Poly.TM.local_np", "Poly.TM.padded", "Poly.TM.query.sound",
    "Poly.TM.uniform", "Poly.Term.polynomial", "Poly.Uniform.graph", "Poly.Visible.uniform",
    "Poly.cache_member", "Poly.complete", "Poly.complete12", "Poly.decode_code",
    "Poly.encode_tuple", "Poly.fields_pack", "Poly.flow_member", "Poly.from_graph",
    "Poly.programs", "Poly.translate_iff", "Poly.unpack_pack", "Poly.value_pack",
    "Rays.Axis.Alike.word", "Rays.Axis.alignedBody", "Rays.Axis.both", "Rays.Axis.boundary",
    "Rays.Axis.common", "Rays.Axis.crossed", "Rays.Axis.offer.once", "Rays.Axis.offers",
    "Rays.Axis.region", "Rays.Axis.repriced", "Rays.Axis.serial", "Rays.Axis.tieLP",
    "Rays.Axis.tight", "Rays.Axis.witnesses", "Rays.Border.Board.read", "Rays.Border.all",
    "Rays.Border.carry", "Rays.Border.certain", "Rays.Border.decode", "Rays.Border.extra",
    "Rays.Border.fourth", "Rays.Border.homes", "Rays.Border.loose", "Rays.Border.minimal",
    "Rays.Border.multiple", "Rays.Border.no", "Rays.Border.occupied", "Rays.Border.one",
    "Rays.Border.prefixGap", "Rays.Border.recoverAll", "Rays.Border.report",
    "Rays.Border.safety", "Rays.Border.series", "Rays.Border.value", "Rays.Border.yes",
    "Rays.Make.bill", "Rays.Make.card", "Rays.Make.easy", "Rays.Make.full", "Rays.Make.result",
    "Rays.Make.same", "Rays.Make.source", "Rays.Make.square", "Rays.Make.three",
    "Rays.Make.threshold", "Rays.Result.cache", "Rays.Result.path", "Rays.Result.static",
    "Rays.Start.Setup.alternatives", "Rays.Start.Setup.complete", "Rays.Start.Setup.force",
    "Rays.Start.Setup.opt", "Rays.Start.Setup.transfer", "Rays.Start.Setup.usable",
    "Rays.Start.Setup.yes", "Rays.Swap.route", "Rays.Switch.clear", "Rays.Switch.homes",
    "Rays.Switch.value", "Rays.Turn.bands", "Rays.Turn.loose", "Rays.Turn.middle",
    "Rays.confirmed", "Rays.decode", "Rays.many", "Rays.near", "Rays.one", "Rays.one_two",
    "Rays.read_path", "Rays.series", "Rays.size12", "Rays.sparse", "Rays.triangle",
    "Rays.unit12", "Reduction.graph12", "Reduction.graph_forced", "Reduction.graph_optional",
    "Reduction.graph_path", "Reduction.graphs_on_lists", "Relay.Roll.fields", "Relay.Roll.path",
    "Relay.Roll.raw", "Relay.Table.levels", "Relay.accepts", "Relay.binary_output",
    "Relay.certify", "Relay.checkable", "Relay.complete", "Relay.criterion", "Relay.direct",
    "Relay.endpoints_eq", "Relay.examine_iff", "Relay.export_correct", "Relay.from_check",
    "Relay.guess_iff", "Relay.history_iff", "Relay.listed", "Relay.locations", "Relay.lower",
    "Relay.machine", "Relay.membership", "Relay.move_opt", "Relay.one_two", "Relay.ordered",
    "Relay.packing_iff", "Relay.pair", "Relay.path_iff", "Relay.positions",
    "Relay.push_locations", "Relay.readers", "Relay.requests_eq", "Relay.result",
    "Relay.static_push", "Relay.stream_eq", "Relay.together", "Relay.transducers",
    "Relay.uniform", "Relay.unit12", "Relay.unpack_status", "Relay.verify", "Relay.words",
    "Seam.Dock.cannot", "Seam.Dock.fallback", "Seam.Dock.fractional", "Seam.Dock.result",
    "Seam.Dock.yes", "Seam.Joint.joined", "Seam.Joint.meet", "Seam.Joint.physical",
    "Seam.Joint.pull", "Seam.Joint.word", "Seam.Key.easy", "Seam.Key.frontier", "Seam.Key.lock",
    "Seam.Key.reduction", "Seam.Kit.core", "Seam.Kit.exact_threshold", "Seam.Kit.full",
    "Seam.Kit.result", "Seam.Kit.square", "Seam.Layout.physical", "Seam.Outcome.bounded",
    "Seam.Outcome.cache", "Seam.Outcome.fallback", "Seam.Outcome.path",
    "Seam.Outcome.reduction", "Seam.Outcome.static", "Seam.Physical.execute",
    "Seam.Physical.valid", "Seam.Pool.extend", "Seam.Port.tight", "Seam.available",
    "Seam.boardBlue", "Seam.boardRed", "Seam.clear", "Seam.constructed", "Seam.correct",
    "Seam.count", "Seam.dock", "Seam.full_service", "Seam.housed", "Seam.locked",
    "Seam.occupied_space", "Seam.optimal", "Seam.prefix_limit", "Seam.scheme_count",
    "Seam.scheme_limit", "Seam.sharp", "Seam.tier_pool", "Seam.vessel", "Tally.Blow.add",
    "Tally.Blow.conductor", "Tally.Blow.pop", "Tally.Money.amounts", "Tally.Money.counts",
    "Tally.Money.execution", "Tally.Money.payments", "Tally.all", "Tally.append_bound",
    "Tally.append_top", "Tally.attach_no", "Tally.attach_yes", "Tally.bad_no", "Tally.bit",
    "Tally.bounded", "Tally.census", "Tally.correct", "Tally.counted_eq", "Tally.counts",
    "Tally.decode", "Tally.fixed", "Tally.formula", "Tally.high", "Tally.highMark",
    "Tally.holes", "Tally.index", "Tally.last_money", "Tally.last_works", "Tally.oneStock",
    "Tally.prices", "Tally.print_bound", "Tally.proportional", "Tally.reach", "Tally.recover",
    "Tally.single_bound", "Tally.single_meets", "Tally.single_room", "Tally.size",
    "Tally.table_iff", "Tally.uniform",
)


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


def cmd(args, cwd, env):
    p = subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,text=True,encoding="utf-8")
    if p.returncode:
        lines=p.stdout.splitlines()
        context="\n".join(t for t in lines if "error" in t.lower())[:2400]
        raise RuntimeError(f"{args[0]} exited {p.returncode}\n{context}\n{p.stdout[-4000:]}")
    return p.stdout


def packages(path, env):
    lock = json.loads((BASE/"lake-manifest.json").read_text())["packages"]
    dirs,commits = [],{}
    for item in lock:
        key,rev = item["name"],item["rev"]
        folder = path/key
        require((folder/".git").exists(),f"missing checkout {folder}")
        here = cmd(["git","rev-parse","HEAD"],folder,env).strip()
        require(here==rev,f"wrong revision of {key}")
        commits[key] = rev
        dst = folder/".lake/build/lib/lean"
        if key == "mathlib":
            require((dst / "Mathlib").is_dir(), "missing compiled mathlib library")
        if dst.is_dir():
            require(not (dst/"Twin.olean").exists() and not (dst/"Twin").exists(),
                    "project name collides with dependency")
            dirs.append(dst)
    require(len(commits) == len(lock) == 9, "unexpected number of dependencies")
    require(commits.get("mathlib")==PIN,"unexpected Mathlib pin")
    return dirs,commits


def sources(dest):
    files = [BASE/"Twin.lean",*sorted((BASE/"Twin").rglob("*.lean"))]
    proj,checksums = {},{}
    for f in files+[BASE/f for f in PROBES]:
        name = f.relative_to(BASE)
        require(not f.is_symlink(),"symlinked source")
        (dest/name).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(f,dest/name)
        checksums[name.as_posix()] = sha256((dest/name).read_bytes()).hexdigest()
        if f not in files:
            continue
        src = f.read_text(encoding="utf8")
        # A conservative screen in addition to kernel replay and axiom analysis.
        forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|extern|implemented_by|"
                     r"native_decide|ofReduceBool|ofReduceNat|elab|syntax|macro|run_cmd|"
                     r"initialize|builtin_initialize|set_option|opaque)\b")
        require(not re.search(forbidden,src),f"review unexpected token in {name}")
        key = ".".join(name.with_suffix("").parts)
        imports = re.findall(r"^import\s+(\S+)\s*$",src,re.MULTILINE)
        require(imports and all(i.startswith(("Mathlib.","Twin.")) for i in imports),
                f"unexpected import in {name}")
        proj[key] = (name,[i for i in imports if i.startswith("Twin.")])
    order = []
    def visit(key):
        if key in order:
            return
        for child in proj[key][1]:
            visit(child)
        order.append(key)
    visit("Twin")
    require(set(proj)==set(order),"module missing from root import tree")
    return order, {k: proj[k][0] for k in order}, checksums, {k: proj[k][1] for k in order}


def analyze(data,order):
    # Parse raw direct dependencies, then propagate axiom names backwards
    # from each axiom. This also handles cycles among generated constants.
    groups,origin,cache,reverse,kind = {},{},{},defaultdict(set),{}
    for line in data.splitlines():
        row = line.split("\t")
        if row[0]=="M":
            require(row[1] not in groups,"duplicate module")
            groups[row[1]] = int(row[2])
        elif row[0]=="A":
            name = row[2]
            require(name not in origin,f"duplicate {name} in {row[1]} and {origin.get(name)}")
            origin[name] = row[1]
            cache[name] = set(row[3:])-{""}
        elif row[0]=="D":
            _,name,k,unsafe = row[:4]
            require(name not in kind and unsafe=="false",f"unsafe or duplicate {name}")
            kind[name] = k
            for dep in set(row[4:])-{""}:
                reverse[dep].add(name)
        else:
            raise ValueError(f"unexpected probe output {line[:180]}")
    require(set(groups)==set(order),"coverage mismatch")
    require(Counter(origin.values())==Counter(groups),"declaration count mismatch")
    require(set(origin)<=kind.keys() and set(reverse)<=kind.keys(),"missing dependency")
    require(len(order) == 698 and len(origin) == 12280, "unexpected project size")
    actual = {x for x,k in kind.items() if k=="axiom"}
    require(actual==ALLOWED and not (actual & origin.keys()),f"unexpected axioms {actual}")
    reached = defaultdict(set)
    for ax in actual:
        stack = [ax]
        while stack:
            node = stack.pop()
            if ax not in reached[node]:
                reached[node].add(ax)
                stack.extend(reverse[node])
    rows = ["module\tdeclaration\tkind\taxioms"]
    for name in sorted(origin,key=lambda n:(origin[n],n)):
        require(cache[name]==reached[name],
                f"independent traversal mismatch {name} {cache[name]} {reached[name]}")
        rows.append("\t".join([origin[name],name,kind[name],",".join(sorted(reached[name]))]))
    for expected in REQUIRED:
        require("Twin."+expected in origin and kind["Twin."+expected]=="theorem",expected)
    return (dict(module_count=len(groups),project_declarations=len(origin),
                 project_kinds=Counter(kind[n] for n in origin),dependency_closure=len(kind),
                 trusted_axioms=sorted(actual),matches=len(rows)-1,modules=groups),
            "\n".join(rows)+"\n")


def main():
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--packages",type=Path,default=BASE/".lake/packages")
    opts.add_argument("--out",type=Path,help="new or empty evidence folder")
    opts.add_argument("--per-module",action="store_true",
                      help="also replay each project module against its imports in a separate process")
    opts.add_argument("--cross",action="store_true",help="run the Lean/Python comparisons")
    opts.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                      help="concurrent build or replay processes (each uses two Lean threads)")
    o = opts.parse_args()
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"), "please enable Python assertions")
    if o.out:
        o.out.mkdir(parents=True,exist_ok=True)
        require(not any(o.out.iterdir()),"use an empty output directory")
    env = os.environ.copy()
    for key in ["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_OPTIONS","PYTHONPATH",
                "GIT_DIR","GIT_WORK_TREE","GIT_INDEX_FILE","GIT_OBJECT_DIRECTORY"]:
        env.pop(key,None)
    env["LEAN_NUM_THREADS"] = "2"
    env["ELAN_TOOLCHAIN"] = (BASE/"lean-toolchain").read_text().strip()
    version = cmd(["lean","--version"],BASE,env).strip()
    require("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
            f"unexpected toolchain {version}")
    upstream,commits = packages(o.packages.resolve(),env)
    with TemporaryDirectory(prefix="twin-recheck-") as temp:
        work = Path(temp)
        out = work/"obj"
        out.mkdir()
        order, paths, hashes, imports = sources(work)
        env["LEAN_PATH"] = os.pathsep.join(map(str,[out,*upstream]))
        def compile_one(mod):
            dst = (out/paths[mod]).with_suffix(".olean")
            dst.parent.mkdir(exist_ok=True,parents=True)
            require(not dst.exists(),"not a fresh build")
            msg = cmd(["lean",*FLAGS,"-o",str(dst),str(paths[mod])],work,env)
            require(dst.is_file() and not msg.strip(),f"{mod} reported {msg[:500]}")
            print("built",mod,file=sys.stderr,flush=True)
        # Never start a module until its dependencies have finished.
        graph = TopologicalSorter(imports)
        graph.prepare()
        with ThreadPoolExecutor(max_workers=o.jobs) as workers:
            pending = {}
            while graph.is_active():
                for name in graph.get_ready():
                    pending[workers.submit(compile_one, name)] = name
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for future in done:
                    future.result()
                    graph.done(pending.pop(future))
        stats,rows = analyze(cmd(["lean",*FLAGS,"Probe.lean"],work,env),order)
        sig = cmd(["lean",*FLAGS,"Signatures.lean"],work,env)
        require("sorryAx" not in sig and "error:" not in sig,"bad signatures")
        log = cmd(["leanchecker","-v","--fresh","Twin"],work,env)
        require(log.strip()=="replaying Twin with --fresh",log[:500])
        print("fresh-environment replay passed",file=sys.stderr,flush=True)
        if o.per_module:
            # The root name is a prefix of the whole library. It contains only
            # imports and no constants. Check the children individually.
            require(stats["modules"]["Twin"] == 0, "root no longer import-only")
            def replay(mod):
                report = cmd(["leanchecker", "-v", mod], work, env)
                require(report.strip() == "replaying " + mod, report[:500])
                print("replayed", mod, file=sys.stderr, flush=True)
                return report
            with ThreadPoolExecutor(max_workers=o.jobs) as workers:
                log += "".join(workers.map(replay, (m for m in order if m != "Twin")))
        stats.update(profile="direct",
                     toolchain=version,upstream=commits,source_sha256=hashes,
                     fresh_replay=True,per_module=len(order)-1 if o.per_module else 0)
        if o.cross:
            for name in CROSS:
                print("cross-check", name, file=sys.stderr, flush=True)
                run = [sys.executable, "-B", str(BASE.parent / "verify" / (name + ".py")),
                       "--lean-dir", str(work), "--extended"]
                stats[name] = json.loads(cmd(run,work,env))
                require(stats[name]["result"]=="PASS","cross-check failed")
        stats["result"] = "PASS"
        if o.out:
            for fn,body in [("axioms.tsv",rows),("signatures.txt",sig),("kernel.txt",log),
                            ("audit.json",json.dumps(stats,sort_keys=True,indent=2)+"\n")]:
                (o.out/fn).write_text(body,encoding="utf-8")
        print(json.dumps({k:v for k,v in stats.items() if k not in
                         {"modules","upstream","source_sha256"}},sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
