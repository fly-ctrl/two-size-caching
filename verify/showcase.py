"""Verify concrete examples using only Python 3.10+ and four JSON files.

No imports of the reduction, any solver, or the other verifiers. The DP uses
the raw request order and a checked upper certificate. No triple is read.
"""
from pathlib import Path
import json


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(file):
    d = json.loads(file.read_text(encoding="ascii"))
    for k, v in d.items():
        xs = [v] if k in ("capacity","target","scale","budget") else v
        need(isinstance(xs,list) and all(type(i) is int and i >= 0 for i in xs), k)
    n = len(d["sizes"])
    need(set(d["sizes"]) == {1,2} and d["capacity"] >= 2, "sizes")
    need(len(d["fees"]) == 2 and min(d["fees"]) > 0, "fees")
    need(sorted(d["word"]) == sorted(list(range(n))*2), "two visits each")
    need(len(d["word"]) == len(d["gap_prices"]), "dual length")
    need(len(d["occupied"]) == n, "primal length")
    return d


def lp(C, w, d, fees, Z, y, u, scale):
    """Occupied units. Exact objective, dual certificate, and rank over F_2."""
    need(scale > 0 and all(scale*f % (i+1) == 0 for i,f in enumerate(fees)), "scale")
    need(C*sum(u) == scale*Z, "dual objective")
    first, inside = {}, set()
    cost, pivots = 0, {}
    for t,i in enumerate(w):
        # Remove the current identity if this is its second visit.
        inside.discard(i)
        need(d[i]+sum(y[k] for k in inside) <= C, "forced service LP")
        if i not in first:
            need(0 <= y[i] <= d[i], "LP box")
            cost += y[i] * (scale*fees[d[i]-1] // d[i])
            first[i] = t
            inside.add(i)
        else:
            need(d[i]*sum(u[first[i]:t]) == scale*fees[d[i]-1], "job price")
        volume = sum(y[k] for k in inside)
        need(volume <= C, "gap LP")
        if volume == C:
            row = sum(1 << j for j in inside if 0 < y[j] < d[j])
            while row:
                k = row.bit_length()-1
                if k not in pivots:
                    pivots[k] = row
                    break
                row ^= pivots[k]
    need(cost == Z*scale and not inside, "LP value")
    need(len(pivots) == sum(0 < z < h for z,h in zip(y,d,strict=True)), "LP rank")
    return len(pivots)


def serve(C, w, d, fees, plan, forced):
    """The encoded address never changes. Count actual misses and check all cells."""
    need(len(plan) == len(d), "address length")
    seen, held = set(), set()
    ram = [None]*C
    bill, counts, transients = 0, [0,0], 0
    for i in w:
        address, keep = divmod(plan[i],2)
        size = d[i]
        need(address % size == 0 and 0 <= address <= C-size, "alignment")
        cells = range(address,address+size)
        second = i in seen
        seen.add(i)
        if i in held:
            need(second and keep, "hit")
            counts[size-1] += 1
        else:
            need(not (second and keep), "lost residence")
            bill += fees[size-1]
            if not (keep or forced):
                continue
            transients += not keep
            for j in cells:
                need(ram[j] is None, "collision")
                ram[j] = i
            held.add(i)
        if second or not keep:
            for j in cells:
                need(ram[j] == i, "moved")
                ram[j] = None
            held.remove(i)
    need(not held and all(i is None for i in ram), "not empty")
    return bill, counts, transients


def both(C, w, d, fees, plan):
    a,x,t = serve(C,w,d,fees,plan,False)
    b,y,h = serve(C,w,d,fees,plan,True)
    need(a == b and x == y and t == 0 and h == 2*(len(d)-sum(x)), "policy mismatch")
    return a,x


def decide(C, w, d, u):
    """Exact at the checked upper bound. Positive-price gaps must be full.

    Split after every charged gap and every change of event direction.
    A block of removals needs no internal test. Only its total matters to
    the future. The state retains exactly one load per pending end block.
    """
    start, end, blocks = set(), {}, []
    for t,i in enumerate(w):
        opening = i not in start
        if t == 0 or opening != blocks[-1][0] or u[t-1]:
            blocks.append((opening,[]))
        blocks[-1][1].append(i)
        if opening:
            start.add(i)
        else:
            end[i] = len(blocks)-1
    states = {()}
    peak, t = 1, 0
    for k,(opening,ids) in enumerate(blocks):
        if opening:
            for i in ids:
                nxt = states.copy()                         # decline job i
                for v in states:
                    if sum(z for _,z in v)+d[i] <= C:         # take all of i
                        x = dict(v)
                        x[end[i]] = x.get(end[i],0)+d[i]
                        nxt.add(tuple(sorted(x.items())))
                states = nxt
                peak = max(peak,len(states))
        else:
            states = {v[1:] if v and v[0][0]==k else v for v in states}
        t += len(ids)
        if u[t-1] > 0:
            states = {v for v in states if sum(z for _,z in v)==C}
        if not states:
            return False, peak, t
    need(states == {()}, "bad final load")
    return True, peak, t


def main():
    folder = Path(__file__).resolve().parents[1] / "examples" / "direct"
    results, examples = {}, {}
    for name,fees in (("equal",[1,1]),("size",[1,2])):
        for label in ("no","yes"):
            s = name+"-"+label
            r = examples[s] = read(folder/(s+".json"))
            C,w,d,Z,B = (r[k] for k in ("capacity","word","sizes","target","budget"))
            need(fees == r["fees"] and B+Z == 2*sum(fees[j-1] for j in d), "budget")
            y,u,k = (r[x] for x in ("occupied","gap_prices","scale"))
            partial = lp(C,w,d,fees,Z,y,u,k)
            bad,_ = both(C,w,d,fees,r["fallback"])
            need(bad == B+1, "fallback bill")
            yes, peak, processed = decide(C,w,d,u)
            need(yes == (label == "yes") == ("exact" in r), "unexpected decision")
            bill,x = both(C,w,d,fees,r["exact"] if yes else r["fallback"])
            need(bill == B + int(not yes), "optimum")
            results[s] = dict(jobs=len(d), services=len(w), capacity=C, target=Z,
                LP_partial=partial, decision=yes, budget=B, optimum_bill=bill,
                hit_counts=x, peak_states=peak, processed=processed)
    # Cross-price control. Use the equal-fee NO word, with fees 1 and 2.
    # A valid upper certificate still exists, obtained by collapsing each
    # middle gap between staggered handoffs. Check all identities anew.
    r = examples["equal-no"]
    u = r["gap_prices"][:]
    # The nonzero price sequence is 1, (2,1,1,1,1,1)^6, 2,1.
    marks = [i for i,z in enumerate(u) if z]
    need([u[i] for i in marks] == [1]+[2,1,1,1,1,1]*6+[2,1], "day prices")
    for j,i in enumerate(marks):
        u[i] = 0 if 1 <= j <= 36 and (j-1)%6 == 3 else 2
    C,w,d = r["capacity"],r["word"],r["sizes"]
    Z = examples["size-no"]["target"]
    lp(C,w,d,[1,2],Z,r["occupied"],u,2)
    bill,x = both(C,w,d,[1,2],r["change"])
    need(bill == 2*sum(d)-Z and bill == examples["size-no"]["budget"], "control")
    need(w != examples["size-no"]["word"], "two constructions unexpectedly have the same order")
    results["equal-no-repriced"] = dict(decision=True, optimum_bill=bill, hit_counts=x)
    print(json.dumps(dict(result="PASS",cases=results),indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
