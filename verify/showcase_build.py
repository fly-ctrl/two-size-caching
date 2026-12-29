"""Emit four raw two-visit examples. Only the optional reproduction uses this module."""
from pathlib import Path
from argparse import ArgumentParser
import json
from capsule import Formula, Spec, build


def encode(plan):
    chosen, home, _ = plan
    return [2 * h + (i in chosen) for i,h in enumerate(home)]


def data(second, sat):
    # (not x) and (x or x or last), with last = y on YES and x on NO.
    F = Formula(2, ((0,0,0),), ((0,0,int(sat)),))
    N = build(F, Spec(1,2,1,second))
    r = N.raw()
    y, dual, _, scale = N.lp()
    fallback = N.schedule((0,0), (2,2), early_tail=True)
    record = dict(capacity=r.capacity, fees=[1,second], sizes=r.size, word=r.word,
                  target=N.target, budget=r.budget, occupied=y, gap_prices=dual,
                  scale=scale, fallback=encode(fallback))
    if sat:
        record["exact"] = encode(N.schedule((0,1), (2,2), early_tail=True))
    elif second == 1:
        # Change x from false to true at the third negative test.
        # Entry takes the old plan. After the switch use the new profile.
        # No request position or price in the equal-fee file is changed.
        x = encode(N.schedule((1,0), (2,2), early_tail=True))
        day = next(j.start[0] for j in N.jobs if j.test == 2 and j.stage == "back")
        record["change"] = [
            x[i] if j.start[0] > day else record["fallback"][i]
            for i,j in enumerate(N.jobs)]
    return (json.dumps(record, separators=(",",":"))+"\n").encode("ascii")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--write", type=Path, help="new directory, omit for byte verification")
    args = p.parse_args()
    dest = args.write or Path(__file__).resolve().parents[1]/"examples"/"direct"
    if args.write:
        dest.mkdir(parents=True)
    for fee, suffix in ((1,"equal"), (2,"size")):
        for yes, label in ((True,"yes"), (False,"no")):
            file = dest / (suffix+"-"+label+".json")
            b = data(fee,yes)
            if args.write:
                with file.open("xb") as out:
                    out.write(b)
            if file.read_bytes() != b:
                raise ValueError("differs from " + str(file))
            print(file.name, len(b), "OK")


if __name__ == "__main__":
    main()
