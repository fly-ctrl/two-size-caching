"""Read and print real binary files and check the bounded parser.

The two halves have the same length, with a final marker on each field.
Padding unsigned payloads with high zeros is permitted. The writer uses
minimal widths. The last two bits of an ill-formed header are not ignored.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random
import subprocess

from certify import check
from relaycross import outputs, unary


def encode(vs, extra=0):
    columns = ["{:0{}b}".format(i,max(1,i.bit_length())+extra) for i in vs]
    return "".join("0"*(len(c)-1)+"1" for c in columns)+"".join(c[::-1] for c in columns)


def parse(x):
    h,r = divmod(len(x),2)
    if r or (h and x[h-1]!="1"):
        return None
    k = h
    fields = []
    for j,c in enumerate(x[:h]):
        if c == "1":
            fields.append(int(x[k:h+j+1][::-1],2))
            k = h+j+1
    check(k==len(x),"trailing")
    return fields


def tests(full):
    for n in range(11 if full else 7):
        for d in product('01',repeat=n):
            yield "".join(d)
    for n in [1,2,3,7,15,31,32,63,64,127,255,511,1024]:
        for j in [0,1,3,4]:
            v = [2,5,2,1,2,0,1,0,1]
            v[j] = 2**n + 7
            yield encode(v)
    r = Random(831253)
    for _ in range(600 if full else 25):
        v = [r.getrandbits(r.randrange(30)) for _ in range(r.randrange(14))]
        x = encode(v,r.randrange(5))
        yield x
        if x:
            i = r.randrange(len(x))
            yield x[:i]+str(1-int(x[i]))+x[i+1:]


def compare(folder,full):
    digest = sha256()
    stats = Counter()

    def invoke(args):
        proc = subprocess.run(["lean","-j","2","-DwarningAsError=true",
                               "--run","BinaryPrint.lean",*args],cwd=folder,
                              text=True,stdout=subprocess.PIPE)
        check(proc.returncode==0,("binary process",proc.returncode,proc.stdout[-500:]))
        digest.update(proc.stdout.encode())
        return iter(proc.stdout.splitlines())

    samples = list(tests(full))
    for start in range(0,len(samples),450):
        batch = samples[start:start+450]
        lines = invoke(["_"+x for x in batch])
        for x in batch:
            ns = parse(x)
            check(json.loads(next(lines))==ns,("decode",x[:80]))
            want = ""
            if ns is not None:
                # L=2, fees 1 and 2, hence the exact bound for this test alphabet.
                cap = len(ns)*6+3
                want = unary([min(i,cap) for i in ns])
                stats["overflow_strings"] += any(i>cap for i in ns)
                stats["read"] += 1
            else:
                stats["malformed"] += 1
            check(next(lines)==want,("clip",x[:80]))
        check(list(lines)==[],"trailing output")

    for a,_,nums in outputs(full,stats):
        fields = a.split(",")
        del fields[4]
        arg = ",".join(fields)
        lines = invoke([arg])
        for v in nums:
            w = next(lines)
            check(w==encode(v) and parse(w)==v,("file",arg))
            stats["bits"]+=len(w)
            stats["natural_numbers"]+=len(v)
            stats["files"]+=1
        check(list(lines)==[],"number of files")
        stats["jobs"]+=len(nums[2])
    return dict(stats,result="PASS",sha256=digest.hexdigest())


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--extended",action="store_true")
    p.add_argument("--lean-dir",type=Path,default=Path(__file__).resolve().parents[1]/"lean")
    a = p.parse_args()
    print(json.dumps(compare(a.lean_dir,a.extended),indent=2,sort_keys=True))
