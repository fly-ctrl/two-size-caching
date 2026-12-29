"""Exhaust the two-object example in the single-tape supplement, Section 1.

No reduction code, proof objects, third-party packages or search heuristics.
"""
from itertools import product
import json
from pathlib import Path


def subsets(xs):
    for flags in product([False, True], repeat=len(xs)):
        yield frozenset(i for i, take in zip(xs, flags, strict=True) if take)


def check(data):
    C, sizes, fees, word, budget = (data[k] for k in ("capacity", "sizes", "fees", "word", "budget"))
    if (C, sizes, fees, word, budget) != (2, [1, 2], [1, 2], [0, 1, 0, 1], 5):
        raise ValueError("expected the two-object example")
    ids = range(len(sizes))
    costs = [fees[d - 1] for d in sizes]
    left = [word.index(i) for i in ids]
    right = [len(word) - 1 - word[::-1].index(i) for i in ids]

    def fits(group, home):
        if home is None:
            return sum(sizes[i] for i in group) <= C
        cells = [x for i in group for x in range(home[i], home[i] + sizes[i])]
        return len(cells) == len(set(cells))

    def histories(home, forced, t=0, before=frozenset()):
        if t == len(word):
            yield 0
            return
        i = word[t]
        fee = 0 if i in before else costs[i]
        # Try every allowed post-service inventory, including immediate eviction.
        for after in subsets(sorted(before | {i})):
            if fits(after | {i} if forced else after, home):
                for rest in histories(home, forced, t + 1, after):
                    yield fee + rest

    result = {}
    aligned = list(product(*(range(0, C - d + 1, d) for d in sizes)))
    for label, choices in (("aggregate", [None]), ("aligned", aligned)):
        profit = max(sum(costs[i] for i in kept)
                     for addr in choices for kept in subsets(ids)
                     if all(fits([i for i in kept if left[i] <= t < right[i]], addr)
                            for t in range(len(word) - 1)))
        opt, force = [min(bill for h in choices for bill in histories(h, f))
                      for f in (False, True)]
        values = dict(path_profit=profit, optional_bill=opt, forced_bill=force)
        if values != data["expected"] or profit + opt != 2 * sum(costs) or not opt <= budget < force:
            raise ValueError((label, values))
        result[label] = values

    fields = [C, budget, len(sizes), *sizes, *word]
    bits = [format(k, "b")[::-1] for k in fields]
    return dict(result="PASS", optima=result, fields=fields,
                unary="".join("0"*v+"1" for v in fields),
                binary="".join("0"*(len(b)-1)+"1" for b in bits) + "".join(bits))


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / "examples" / "two-objects.json"
    print(json.dumps(check(json.loads(path.read_text(encoding="ascii"))), indent=2))
