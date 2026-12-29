"""Finite, constructive arithmetic for the additive-gap theorem.

Alphabet and positive fees are fixed. The bounds here are in their VALUES.
This module has no LP solver. It emits ordinary, indivisible jobs.
"""
from dataclasses import dataclass
from math import gcd
from typing import Optional

from certify import check
from model import Spec


def norm(s):
    g = gcd(s.a, s.b)
    return g, s.a // g, s.b // g


def solve_linear(a, b, d):
    """A canonical integer solution to a*x + b*y = d, if one exists."""
    g = gcd(a, b)
    if d % g:
        return None
    u, v = a // g, b // g
    x = (d // g) * pow(u, -1, v) % v
    return x, (d - a * x) // b


def witness(s: Spec, d: int) -> Optional[tuple[int, int]]:
    _, a, b = norm(s)
    e = solve_linear(s.ca, s.cb, d)
    if e is None:
        return None
    f = gcd(s.ca, s.cb)
    for k in range(a * b):
        x = e[0] + k * (s.cb // f)
        y = e[1] - k * (s.ca // f)
        if (a * d >= s.ca * (a * x % b) and b * d >= s.cb * (b * y % a)):
            return x, y
    return None


def sigma(s):
    return next(d for d in range(1, min(s.ca, s.cb) + 1) if witness(s, d) is not None)


def margins(n, m, r, H):
    check(H >= n*r and (H-n*r) % m == 0, "margins")
    return [r]*(n-1) + [H-(n-1)*r]


def transport(rows, cols, signed):
    """Integer table with prescribed margins. Nonnegative version puts
    one token in the bottom right cell before using the greedy rule."""
    r, c = list(rows), list(cols)
    p, q = len(r), len(c)
    t = [[0] * q for _ in r]
    check(sum(r) == sum(c), "margin balance")
    if signed:
        for i in range(p-1):
            t[i][-1] = r[i]
        t[-1][:-1] = c[:-1]
        t[-1][-1] = c[-1]-sum(r[:-1])
    else:
        check(min(r+c) >= 0 and min(r[-1], c[-1]) >= 1, "strict corner")
        t[-1][-1] = 1
        r[-1] -= 1
        c[-1] -= 1
        for i in range(p):
            for j in range(q):
                z = min(r[i], c[j])
                t[i][j] += z
                r[i] -= z
                c[j] -= z
    check([sum(z) for z in t] == rows and [sum(z) for z in zip(*t)] == cols,
          "transport")
    return t


def bars(seq, period):
    """Unique finite signed starts whose length-period intervals sum to seq."""
    live = 0
    starts = []
    for i, x in enumerate(seq):
        if i >= period:
            live -= starts[i-period]
        k = x-live
        starts.append(k)
        live += k
        check(not k or i + period <= len(seq), "division remainder")
    return tuple(starts)


@dataclass(frozen=True)
class Profile:
    spec: Spec
    delta: int
    u: int
    v: int
    D: int
    p: int
    q: int
    slack: tuple[int, ...]      # in gcd units
    small: tuple[int, ...]      # signed multiplicities of starts
    large: tuple[int, ...]

    def jobs(self):
        """Start and end in ticks, physical size, sign (+1 R, -1 F), multiplicity."""
        for d, length, xs in ((self.spec.a, self.p, self.small),
                              (self.spec.b, self.q, self.large)):
            for t, x in enumerate(xs):
                if x:
                    yield t, t + length, d, (1 if x > 0 else -1), abs(x)


def synth(s: Spec, d=None):
    """Produce the two schedules in the proof on exactly p*q ticks."""
    if d is None:
        d = sigma(s)
    sol = witness(s, d)
    if sol is None or d <= 0:
        raise ValueError("outside the positive spectrum")
    u, v = sol
    _, a, b = norm(s)
    A, B = s.ca, s.cb
    D = gcd(b*A, a*B)
    p, q = b*A//D, a*B//D
    H = d*a*b//D
    check(H == p*a*u + q*b*v and gcd(p, q) == 1, "tick scale")
    T = transport(margins(p, b, a*u % b, H), margins(q, a, b*v % a, H), False)
    base = [[solve_linear(a, b, z) for z in row] for row in T]
    I = [(u-sum(x for x, _ in r))//b for r in base]
    J = [(sum(y for _, y in r)-v)//a for r in zip(*base)]
    Z = transport(I, J, True)
    slack, xs, ys = [], [], []
    for t in range(p*q):
        i, j = t % p, t % q
        x, y = base[i][j]
        z = Z[i][j]
        slack.append(T[i][j])
        xs.append(x + b*z)
        ys.append(y - a*z)
    return Profile(s, d, u, v, D, p, q, tuple(slack), bars(xs, p), bars(ys, q))


def verify(P):
    """Recompute every active load, using only whole-interval signed counts."""
    s = P.spec
    g, a, b = norm(s)
    T = P.p*P.q
    load = [0]*(T+1)
    gain, num, jobs = 0, 0, 0
    for i, j, d, sign, count in P.jobs():
        check(0 <= i < j <= T and count > 0, "interval")
        check(d*(j-i)*P.D == s.cost(d)*a*b*g, "unit price")
        diff = d*sign*count
        load[i] += diff
        load[j] -= diff
        gain += s.cost(d)*sign*count
        jobs += count
    for i, x in enumerate(load[:-1]):
        num += x
        check(num >= 0 and num == P.slack[i]*g, "negative or wrong row")
    check(num > 0 and num+load[-1] == 0 and gain == P.delta > 0, "last row or gap")
    return jobs

