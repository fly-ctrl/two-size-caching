"""Independent finite constructor. Columns 1..n, task/object IDs 0..J-1.

Only the Raw record is submitted to a cache solver. No graph or date is
part of that record. No dependency on an earlier project or a solver.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm
from typing import Iterable


@dataclass(frozen=True)
class Spec:
    a: int = 1
    b: int = 2
    ca: int = 1
    cb: int = 1

    def __post_init__(self):
        if not (0 < self.a < self.b and self.ca > 0 and self.cb > 0):
            raise ValueError("positive sizes a < b and positive integer costs required")
        if not all(isinstance(v, int) for v in (self.a, self.b, self.ca, self.cb)):
            raise TypeError("normalize rational costs first")

    @classmethod
    def rational(cls, a, b, x, y):
        x, y = Fraction(x), Fraction(y)
        unit = lcm(x.denominator, y.denominator)
        return cls(a, b, int(x * unit), int(y * unit)), unit

    @property
    def L(self):
        return lcm(self.a, self.b)

    @property
    def m(self):
        return self.L // self.a

    @property
    def h(self):
        return self.L // self.b

    @property
    def x(self):
        return self.b * self.ca

    @property
    def y(self):
        return self.a * self.cb

    def cost(self, d):
        if d not in (self.a, self.b):
            raise ValueError("third size")
        return self.ca if d == self.a else self.cb


def pairs(n):
    return tuple(combinations(range(1, n+1), 2))


def independent(n, edges, k):
    for ss in combinations(range(1, n+1), k):
        if all(i not in ss or j not in ss for i, j in edges):
            return ss
    return None


def pad_graph(n, edges, k, s):
    """Universal vertices, not isolated vertices. Preserves IS for k >= 2."""
    if k < 2 or k > n:
        raise ValueError("padding requires 2 <= k <= n")
    m = max(n, k*s.m)
    return m, tuple(edges) + tuple((i,j) for i,j in pairs(m) if j > n)


@dataclass(frozen=True)
class Job:
    start: tuple[int, int]
    end: tuple[int, int]
    d: int
    stage: str
    column: int
    copy: int
    test: int


@dataclass(frozen=True)
class Raw:
    capacity: int
    word: tuple[int, ...]
    size: tuple[int, ...]
    price: tuple[int, ...]
    forced: bool
    budget: int

    @property
    def baseline(self):
        return sum(self.price[j] for j in self.word)

    def wire(self):
        """Integers only. The oracle does not even receive the budget."""
        data = (len(self.size), len(self.word), self.capacity, int(self.forced),
                *self.size, *self.price, *self.word)
        return " ".join(map(str, data)) + "\n"


@dataclass(frozen=True)
class Network:
    spec: Spec
    n: int
    k: int
    edges: tuple[tuple[int, int], ...]
    tests: tuple[tuple[int,...], ...]
    jobs: tuple[Job,...]
    terminal: int
    target: int
    rounds: int

    @property
    def C(self):
        return self.k * self.spec.L

    def events(self, *, reverse_ties=False, wrong=False):
        pts = []
        for j, task in enumerate(self.jobs):
            for start, point in ((True, task.start), (False, task.end)):
                pts.append((point, start, j))
        pts.sort(key=lambda t: (t[0], t[1] ^ wrong, -t[2] if reverse_ties else t[2]))
        return pts

    def raw(self, forced=False, *, reverse_ties=False, wrong=False):
        d = [e.d for e in self.jobs]
        word = []
        z = self.target
        for _, _, j in self.events(reverse_ties=reverse_ties, wrong=wrong):
            word.append(j)
            if forced:
                word.extend((len(d), len(d)))
                d.append(self.spec.b)
                z += self.spec.cb
        costs = tuple(map(self.spec.cost, d))
        return Raw(self.C + (self.spec.b if forced else 0), tuple(word),
                   tuple(d), costs, forced, 2*sum(costs)-z)


def build(n: int, edges: Iterable[tuple[int,int]], k: int, s: Spec,
          *, rounds=None, filters=True, bridge=True, double=False) -> Network:
    """Optional arguments are used only for negative controls."""
    e = tuple(edges)
    if not (1 <= k <= n and len(e) == len(set(e)) and
            all(1 <= i < j <= n for i, j in e)):
        raise ValueError("bad graph or k")
    times = n*k*s.h + 1 if rounds is None else rounds
    agenda = (((),) if filters else ()) + e
    return assemble(n, k, s, agenda*times, e, times, bridge=bridge, double=double)


def assemble(n, k, s, tests, e=(), times=0, *, bridge=True, double=False):
    """One initial checkpoint, then one new checkpoint after every test."""
    jobs = []
    t = 0
    for j in range(len(tests)+1):
        for v in range(1, n+1):
            jobs.extend(Job((t,v), (t+s.y,v), s.b, "state", v, i, j)
                        for i in range(s.h))
        t += s.y
        if j == len(tests):
            break
        marked = tests[j]
        u = t+s.x+s.y
        for stage in ("first", "last"):
            for v in range(1, n+1):
                mid = t + (s.x if v in marked else s.y)
                if stage == "first":
                    l, r = t, mid
                    d, count = (s.a, s.m-1) if v in marked else (s.b, s.h)
                else:
                    l, r = mid, u
                    d, count = (s.b, s.h) if v in marked else (s.a, s.m)
                jobs.extend(Job((l,v), (r,v), d, stage, v, i, j)
                            for i in range(count))
        if bridge:
            jobs.extend(Job((t,n+1), (t+s.x,0), s.a, "bridge", 0, i, j)
                        for i in range(1+int(double)))
        t = u
    z = k*(s.h*s.cb + len(tests)*(s.m*s.ca + 2*s.h*s.cb))
    return Network(s, n, k, e, tests, tuple(jobs), t, z, times)


def plan(N, chosen):
    """Explicit aligned addresses for all selected jobs. Absent keys are skipped."""
    s = N.spec
    if (len(set(chosen)) != N.k or any(i in chosen and j in chosen for i,j in N.edges)
            or any(i < 1 or i > N.n for i in chosen)):
        raise ValueError("not a witness")
    base = {v:s.L*i for i,v in enumerate(sorted(chosen))}
    addr = {}
    for j, e in enumerate(N.jobs):
        if e.stage == "bridge":
            active = [v for v in N.tests[e.test] if v in base]
            if active:
                addr[j] = base[active[0]] + s.L - s.a
        elif e.column in base:
            addr[j] = base[e.column] + e.copy*e.d
    return addr


def certificate(N):
    """LP units. Each nonzero original coordinate is exactly a."""
    s = N.spec
    if N.k*s.m > N.n:
        raise ValueError("enlarge the graph first")
    return tuple(s.a if (0 < e.column <= N.k*s.m and e.copy == 0) else 0
                 for e in N.jobs)

