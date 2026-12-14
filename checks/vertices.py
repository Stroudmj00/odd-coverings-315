"""Independent integer replay of the last comparison in the 315 preprint.

Run with Python 3.10+ from any directory. No external libraries, no Lean
imports and no cached totals. The input consists of the price coefficients
and two constant terms. This does not establish the exterior comparison.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
from time import monotonic

DATA = Path(__file__).resolve().parent.parent / "lean" / "data"
S = 10**18
I = range(5)
ROOTS = (0, 0, 1, 1, 1)
LAYOUTS = list((a, b, c) for a in range(2)
               for b, c in [(0,0), (0,1), (0,2), (2,1), (2,2), (2,3)])
WEIGHTS = [
    (117211, 117642, 88382, 88382, 88382),
    (115671, 134978, 83117, 83117, 83117),
    (108970, 108892, 105915, 88111, 88113),
    (111028, 133940, 89560, 82737, 82736),
    (108752, 108751, 110747, 85875, 85875),
    (108272, 108272, 94580, 103548, 85328),
    (123962, 101541, 91499, 91499, 91499),
    (107889, 123641, 89489, 89491, 89491),
    (103675, 96698, 110274, 94676, 94676),
    (99281, 125755, 92943, 91008, 91011),
    (100535, 100531, 99031, 99953, 99950),
    (97074, 97071, 99686, 110753, 95416),
]
# The initial mark at ternary exponent 0 is present for every column.
OPTIONS = [tuple(1 + (ROOTS[i] == x) + (i == y) for i in I)
           for x, y in product(range(2), I)]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def rows(name):
    return [[int(x) for x in s.split()] for s in
            (DATA / (name + ".txt")).read_text(encoding="ascii").splitlines()]


def ceil(a, b):
    return -(-a // b)


def omitted():
    def cap(c, d, k):
        return Fraction(5*c*(d*(3+k))**3, 3**k)
    t = 20 * (cap(12, 19, 0) + cap(8, 19, 0)) / 5**19
    for d in range(1, 19):
        t += (1 if d == 1 else Fraction(10, 5**d)) * cap(8, d, 226//d - 2)
    require(t < Fraction(1, 40000), "omitted terms")
    print("Omitted cost per cell <", ceil(t.numerator*S, t.denominator), "/", S)


def profiles(row):
    """Compute the three charges for every depth and initial count pair."""
    def value(n):
        return sum(w*max(n-t, 0) for t, w in row)

    def reward(d, n):
        total = 0
        for t, w in row:
            q, r = divmod(max(t-n, 0), d)
            total += ceil(w*(3*d-2*r), 6*3**q)
        return total

    start = [(value(n), reward(1, n)) for n in range(4)]
    table = [None] * 18
    acc = {(a, b): (0, 0, 0) for a, b in product(range(1, 4), repeat=2)}
    # Column j participates at every depth starting at j+1. Round before
    # adding depths and choose the partner only after this sum is complete.
    for j in range(17, 0, -1):
        d = j + 1
        p = 5**d
        for (a, b), (v, e, g) in acc.items():
            n = a + j*b
            h = 4 * reward(d, n)
            acc[a,b] = (v + ceil(4*value(n), p*j),
                        e + ceil(h, p*j*d), g + ceil(h, p*d))
        table[j] = [[tuple(acc[x,y] for x, y in zip(a, b)) for b in OPTIONS]
                    for a in OPTIONS]
    return [[start[x] for x in a] for a in OPTIONS], table


def partners(table, weights, span):
    """For each anchor, optimize one partner per column across all depths."""
    w0, w1, w2, w3, w4 = [1800*w for w in weights]
    c0, c1, c2, c3, c4 = span
    scores = [[0]*5 for _ in OPTIONS]
    for depth_sum in table[1:]:
        for score, choices in zip(scores, depth_sum):
            best = [0]*5
            for x0, x1, x2, x3, x4 in choices:
                base = (c0*x0[0] + c1*x1[0] + c2*x2[0] + c3*x3[0] + c4*x4[0]
                        + max(w0*x0[2], w1*x1[2], w2*x2[2], w3*x3[2], w4*x4[2]))
                best[0] = max(best[0], base + w0*x0[1])
                best[1] = max(best[1], base + w1*x1[1])
                best[2] = max(best[2], base + w2*x2[1])
                best[3] = max(best[3], base + w3*x3[1])
                best[4] = max(best[4], base + w4*x4[1])
            for i in I:
                score[i] += best[i]
    return scores


def vertex_data(layout, weights, u):
    a, b, c = layout
    s = [6-2*(c == i)-(u == i) for i in I]
    span = [300 * weights[i]*s[i] for i in I]
    vertices = []
    for r,d,h in product(range(2), I, I):
        area = [15 - 4*(ROOTS[i] == a) - 4*(i == b) -
                (ROOTS[i] == r) - (d == i) for i in I]
        mass = [15*s[i]*area[i]-225*(h == i) for i in I]
        require(min(mass) >= 0, "negative mass")
        first = [weights[i]*max(mass[i]-60*s[i], 0) for i in I]
        bonus = [90*weights[i]*(area[i]-4) for i in I]
        vertices.append(((r,d,h), sum(weights[i]*mass[i] for i in I), first, bonus))
    return span, vertices


def sum_maxima(profs, weights, span, vertices):
    bills = [0]*len(vertices)
    for starts, table in profs:
        scores = partners(table, weights, span)
        for idx, (_, _, (f0,f1,f2,f3,f4), (k0,k1,k2,k3,k4)) in enumerate(vertices):
            best = 0
            for (x0,x1,x2,x3,x4), (e0,e1,e2,e3,e4) in zip(starts, scores):
                cost = (f0*x0[0] + f1*x1[0] + f2*x2[0] + f3*x3[0] + f4*x4[0] +
                        max(e0+k0*x0[1], e1+k1*x1[1], e2+k2*x2[1],
                            e3+k3*x3[1], e4+k4*x4[1]))
                best = max(best, cost)
            bills[idx] += best
    return bills


def main():
    tm = monotonic()
    omitted()
    bundles = rows("bundles")
    (capital,), reserve = rows("reserve")
    z = rows("steps")[3][0] + capital
    require((len(bundles), len(reserve), z) == (270, 225, 6282072335555758), "inputs")
    charges = [[(t, w) for t,w in enumerate(row, 1) if w] for row in bundles]
    charges += [[(t,w)] for t,w in enumerate(reserve, 1) if w]
    require(all(t > 0 and w > 0 for row in charges for t,w in row), "sign")
    total = sum(w for row in charges for t,w in row)
    require(total <= 12*S, "slope")
    require(len(WEIGHTS) == len(LAYOUTS) == 12, "layouts")
    print("Stored slope =", total, "/", S, flush=True)
    profs = [profiles(row) for row in charges if row]
    gaps = []
    for ell, (layout, weights) in enumerate(zip(LAYOUTS, WEIGHTS)):
        require(min(weights) > 0 and len(weights) == 5, "weights")
        fixup = 1800*(S//40000)*sum(weights)
        for u in I:
            span, v = vertex_data(layout, weights, u)
            bills = sum_maxima(profs, weights, span, v)
            for ((r,d,h), mass, _, _), bill in zip(v, bills):
                lhs, rhs = bill + fixup, (S-z)*mass
                key = ell,u,r,d,h
                require(lhs < rhs, (key, lhs, rhs))
                gaps.append((rhs-lhs, key, lhs, rhs))
        print("Layout", ell, layout, "minimum gap", min(gaps[-250:])[0], flush=True)
    require(len(gaps) == 3000, "vertex count")
    print("Minimum integer gap, vertex (layout,u,r,d,eta), LHS, RHS")
    print(min(gaps))
    ratio, key = min((Fraction(gap, rhs), key) for gap,key,_,rhs in gaps)
    print("Minimum gap/RHS =", ratio, "at", key)
    print("PASS. All 3000 strict comparisons.", round(monotonic()-tm, 2), "seconds.")


if __name__ == "__main__":
    main()
