#!/usr/bin/env python3
"""Build the two LaTeX documents with pdfTeX in isolated temporary folders.
The default compares both results to the supplied PDFs. Use --out to retain
the output. Use --no-match for a different TeX installation.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PAPERS = {"capsule": "two-sizes-suffice", "formal": "single-tape-supplement"}
EPOCH = "1798502400"

def require(test,msg):
    if not test:raise ValueError(msg)


def digest(data):
    return sha256(data).hexdigest()


def closure(name):
    live=set()
    def visit(stem):
        require(re.fullmatch(r"[A-Za-z0-9_-]+",stem),stem)
        if stem in live:return
        live.add(stem)
        f=HERE/(stem+".tex")
        for target in re.findall(r"\\input\{([^}]+)\}",f.read_text(encoding="utf8")):
            visit(target.removesuffix(".tex"))
    visit(name)
    return sorted(live)


def build(name,dst,src,env):
    with TemporaryDirectory(prefix="two-sizes-tex-") as w:
        folder=Path(w)
        h=sha256()
        for key in src:
            file=HERE/(key+".tex")
            require(not file.is_symlink(),file)
            h.update(key.encode()+b"\0"+file.read_bytes()+b"\0")
            shutil.copyfile(file,folder/file.name)
        # pdfTeX normally mixes the local working path into its document ID.
        # Set a deterministic 128-bit ID based solely on the input files.
        token=h.hexdigest()[:32]
        driver="\\pdftrailerid{<"+token+"><"+token+">}\n\\input{"+name+".tex}\n"
        (folder/"build.tex").write_text(driver,encoding="utf8")
        passes=[]
        for i in range(3):
            p=subprocess.run(["pdflatex","-no-shell-escape","-interaction=nonstopmode",
                     "-file-line-error","-halt-on-error","-jobname="+name,"build.tex"],
                     cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            out=p.stdout.decode("utf8","replace")
            require(p.returncode==0,out[-2000:])
            passes.append(digest((folder/(name+".pdf")).read_bytes()))
        warnings=[line[:300] for line in out.splitlines()
                  if re.search(r"Warning|Overfull|Underfull|Missing character|undefined reference",line)]
        require(not warnings,(name,warnings[:8]))
        require(passes[1]==passes[2],(name,"unstable passes"))
        require(not dst.exists(),"refusing to overwrite "+str(dst))
        dst.write_bytes((folder/(name+".pdf")).read_bytes())
        return dict(id=token,log_warnings=0,passes=len(passes),stable_last_two=True)



def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new or empty destination")
    parser.add_argument("--no-match", action="store_true", help="skip reference byte comparison")
    parser.add_argument("--only", choices=PAPERS)
    args = parser.parse_args()
    if args.no_match and not args.out:
        parser.error("--no-match requires --out")
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC")
    for key in ("TEXINPUTS", "TEXMFOUTPUT", "TEXFORMATS", "TEXPOOL", "BIBINPUTS"):
        env.pop(key, None)
    v = subprocess.check_output(["pdflatex","--version"],env=env,text=True)
    report = {"tex":v.splitlines()[0], "epoch":EPOCH, "papers":{}}
    with TemporaryDirectory(prefix="two-sizes-pdf-") as scratch:
        dest = args.out or Path(scratch)
        dest.mkdir(exist_ok=True, parents=True)
        require(not any(dest.iterdir()), "use an empty output folder")
        used = set()
        for name, stem in PAPERS.items():
            if args.only and name != args.only:
                continue
            filename = stem + ".pdf"
            print("Building", filename, file=sys.stderr, flush=True)
            inputs = closure(name)
            used.update(inputs)
            path = dest/filename
            info = build(name, path, inputs, env)
            if not args.no_match:
                require(path.read_bytes() == (HERE/filename).read_bytes(),
                        f"{filename} differs. Compare TeX versions and fonts, or use --no-match with --out.")
            info.update(sources=inputs, sha256=digest(path.read_bytes()),
                        file=filename, matched_reference=not args.no_match)
            report["papers"][name] = info
        if not args.only:
            require({p.stem for p in HERE.glob("*.tex")} == used, "unexpected TeX file")
    print(json.dumps(dict(report, result="PASS"), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
