"""Certificates evaluated with integer arithmetic. The LP check only needs
the two-occurrence word, page metadata, a primal vector, and dual prices.
"""


def check(value, why):
    if not value:
        raise AssertionError(why)


def endpoints(raw):
    check(len(raw.word) == 2*len(raw.size) == 2*len(raw.price), "length")
    a, b = [-1]*len(raw.size), [-1]*len(raw.size)
    for t, j in enumerate(raw.word):
        check(0 <= j < len(a), "unknown ID")
        if a[j] < 0:
            a[j] = t
        else:
            check(b[j] < 0, "third visit")
            b[j] = t
    check(min(b) > 0, "missing second visit")
    return a, b


def shape(N, *, standard=True):
    s = N.spec
    J, H = len(N.jobs), len(N.tests)
    if standard:
        check(N.rounds == 1+N.n*N.k*s.h, "round count")
        check(N.tests == (((),)+N.edges)*N.rounds, "order")
        check(J == N.n*s.h + H*(N.n*(s.m+2*s.h)+1) - 2*N.rounds*len(N.edges),
              "job count")
    check(N.target*s.a*s.b == N.C*N.terminal, "area")
    for e in N.jobs:
        check(0 <= e.start[0] < e.end[0] <= N.terminal, "dates")
        check(0 <= e.start[1] <= N.n+1 and 0 <= e.end[1] <= N.n+1, "columns")
        check(e.d * (e.end[0]-e.start[0]) == s.a*s.b*s.cost(e.d), "price")
    for forced in (False, True):
        raw = N.raw(forced)
        check(len(raw.word) == (6 if forced else 2)*J, "trace length")
        check(all(d <= raw.capacity for d in raw.size), "object too large")
        check(raw.budget >= 0, "negative budget")
        endpoints(raw)


def physical(N, addr, forced, reverse_ties=False, *, extra=0):
    """A literal bitmap of the aligned, immovable address contract."""
    raw = N.raw(forced, reverse_ties=reverse_ties)
    _, end = endpoints(raw)
    owner = [None]*raw.capacity
    resident = set()
    bill = 0
    peak = 0
    saved = set()
    for t, j in enumerate(raw.word):
        d = raw.size[j]
        wants = j in addr or j >= len(N.jobs)
        off = addr.get(j, N.C)
        hit = j in resident
        check(hit == (wants and t == end[j]), "wrong hit")
        cells = range(off, off+d)
        if hit:
            saved.add(j)
        else:
            bill += raw.price[j]
            if not wants and not forced:
                continue
            check(off >= 0 and off % d == 0 and off+d <= len(owner), "alignment")
            for i in cells:
                check(owner[i] is None, "collision")
                owner[i] = j
            resident.add(j)
        peak = max(peak,len(owner)-owner.count(None))
        if not wants or t == end[j]:
            for i in cells:
                check(owner[i] == j, "moved")
                owner[i] = None
            resident.remove(j)
    check(not resident and not any(i is not None for i in owner), "residue")
    check(set(addr) == {i for i in saved if i < len(N.jobs)}, "selected IDs")
    check(bill == raw.budget + extra, "bill")
    return bill, peak


def decode(N, ids):
    """Recover a stable independent set from a subset, checking actual dates."""
    s = N.spec
    q = 0
    states = [[0]*N.n for _ in range(len(N.tests)+1)]
    reward = 0
    for (d,_), start, j in N.events():
        if j not in ids:
            continue
        e = N.jobs[j]
        q += e.d if start else -e.d
        check(0 <= q <= N.C, "infeasible selection")
        if start:
            reward += s.cost(e.d)
            if e.stage == 'state':
                states[e.test][e.column-1] += e.d
    check(q == 0 and reward == N.target, "not a threshold selection")
    for row in states:
        check(sum(row) == N.C and all(v % s.b == 0 and v <= s.L for v in row), "state")
    for v, w in zip(states,states[1:]):
        a = b = 0
        for x, y in zip(v,w):
            a += x
            b += y
            check(a >= b, "increased prefix")
    h = len(N.edges)+1
    for j in range(0,len(N.tests),h):
        row = states[j]
        if row == states[j+h]:
            ss = {i+1 for i,x in enumerate(row) if x == s.L}
            check(len(ss) == N.k and all(i not in ss or j not in ss for i,j in N.edges),
                  "decoded set")
            return ss
    raise AssertionError("no stationary round")


class Forest:
    """Full column rank of a consecutive-ones matrix after differencing."""
    def __init__(self):
        self.parent = {}

    def root(self, x):
        p = self.parent
        p.setdefault(x,x)
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def link(self, x, y):
        x, y = self.root(x), self.root(y)
        check(x != y, "tight columns dependent")
        self.parent[y] = x


def lp_check(raw, units, prices, upper, scale, *, dense=False):
    """Validate primal/dual equality and a full set of independent tight rows.

    Rows are the after-event gaps, or the strict interiors for forced
    service. prices and upper are scaled dual multipliers on rows and boxes.
    """
    lo, hi = endpoints(raw)
    n,T = len(raw.size),len(raw.word)
    check(len(units) == n == len(upper) and len(prices) == T, "LP dimension")
    check(scale > 0 and min(prices) >= 0 and min(upper) >= 0, "dual sign")
    diff = [0]*(T+1)
    partial = []
    value = 0
    for j, x in enumerate(units):
        d = raw.size[j]
        check(0 <= x <= d and scale*raw.price[j] % d == 0, "box or scale")
        value += x*(scale*raw.price[j]//d)
        lo[j] += int(raw.forced)
        diff[lo[j]] += x
        diff[hi[j]] -= x
        if 0 < x < d:
            partial.append(j)
    prefix, tight, level, dual = [0], [0], 0, 0
    for t, j in enumerate(raw.word):
        level += diff[t]
        b = raw.capacity - (raw.size[j] if raw.forced else 0)
        check(0 <= level <= b, "primal capacity")
        prefix.append(prefix[-1]+prices[t])
        tight.append(tight[-1]+int(level == b))
        dual += prices[t]*b
    for j,d in enumerate(raw.size):
        check((prefix[hi[j]]-prefix[lo[j]]+upper[j])*d >= scale*raw.price[j], "dual row")
        dual += upper[j]*d
    check(value == dual == scale*(raw.baseline-raw.budget), "objective mismatch")
    forest = Forest()
    for j in partial:
        forest.link(tight[lo[j]],tight[hi[j]])
    if dense:
        # Independent binary elimination on the actual tight rows. For a
        # consecutive-ones matrix a full rank result mod 2 suffices over Q.
        pivots = {}
        for t in range(T):
            if tight[t+1] == tight[t]:
                continue
            row = sum(1 << k for k,j in enumerate(partial) if lo[j] <= t < hi[j])
            while row:
                b = row.bit_length()-1
                if b not in pivots:
                    pivots[b] = row
                    break
                row ^= pivots[b]
        check(len(pivots) == len(partial), "binary rank mismatch")
    return dict(objects=n, partial=len(partial), tight=tight[-1], value=value//scale)


def lp_data(N, raw, primal, *, reverse_ties=False):
    """A compressed dual uses the original dates, and guard upper bounds."""
    s = N.spec
    J = len(N.jobs)
    g = list(primal)+[s.b]*(len(raw.size)-J)
    d = [event[0][0] for event in N.events(reverse_ties=reverse_ties)]
    prices = [0]*len(raw.word)
    for i,(last,cur) in enumerate(zip(d,d[1:])):
        prices[3*i+1 if raw.forced else i] = cur-last
    upper = [0]*J + [s.a*s.cb]*(len(raw.size)-J)
    return g, prices, upper, s.a*s.b

