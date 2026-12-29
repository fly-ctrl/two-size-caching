"""Check the small independent reader against all subsets of tiny words."""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import json
import showcase as demo


def check(n, counts):
    for word in sorted(set(permutations(list(range(n))*2))):
        counts["words"] += 1
        interval = [(word.index(j),len(word)-1-word[::-1].index(j)) for j in range(n)]
        for sizes in product((1,2),repeat=n):
            # Each set of IDs gives a literal vector of load after each service.
            loads = [tuple(sum(sizes[i] for i,(l,r) in enumerate(interval)
                     if take[i] and l<=t<r) for t in range(2*n))
                     for take in product((0,1),repeat=n)]
            counts["subsets"] += len(loads)
            for C in range(1,sum(sizes)+2):
                covers = [sum(1<<t for t,a in enumerate(row) if a==C)
                          for row in loads if max(row)<=C]
                for mask in range(1<<(2*n)):
                    full = tuple((mask>>t)&1 for t in range(2*n))
                    ok = any(mask & b == mask for b in covers)
                    ans, _, _ = demo.decide(C, word, sizes, full)
                    demo.need(ans==ok, (C,word,sizes,mask))
                    counts["decisions"] += 1
                    counts["feasible"] += ans


def reject(counts, test):
    try:
        test()
    except ValueError:
        counts["mutations_rejected"] += 1
        return
    raise ValueError("invalid certificate accepted")


def test(full):
    out = Counter()
    for n in range(1,4 if full else 3):
        check(n,out)
    dir = Path(__file__).resolve().parents[1] / "examples" / "direct"
    raw = demo.read(dir/"equal-yes.json")
    C,w,d,Z = (raw[k] for k in ("capacity","word","sizes","target"))
    y,u,p = raw["occupied"],raw["gap_prices"],raw["exact"]
    reject(out,lambda: demo.lp(C,w,d,[1,1],Z,[3]+y[1:],u,2))
    reject(out,lambda: demo.lp(C,w,d,[1,1],Z,y,u[::-1],2))
    reject(out,lambda: demo.lp(C,w,d,[1,1],Z,y,u,1))
    reject(out,lambda: demo.both(C,w,d,[1,1],[2]+p[1:]))
    reject(out,lambda: demo.both(C,w,d,[1,1],[k%2 for k in p]))
    # A one-slot bypass can be feasible while transient placement is impossible.
    demo.serve(2,[0,1,1,0],[2,1],[1,1],[1,0],False)
    reject(out,lambda: demo.serve(2,[0,1,1,0],[2,1],[1,1],[1,0],True))
    return dict(out,result="PASS")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true")
    print(json.dumps(test(parser.parse_args().full),indent=2,sort_keys=True))
