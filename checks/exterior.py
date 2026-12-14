"""Second implementation of the arithmetic through the exterior price.

Pure Python integer arithmetic, independent of the Lean compiler. Reconstructs
the prime stages, the two compression maps, both local price plans, the
reserve, and the diagonal contradiction. Run vertices.py for the final
five-cell test. These checks supplement the Lean proof of the inequalities.
"""
from bisect import bisect_right
from functools import cache
from itertools import accumulate
from math import isqrt
from pathlib import Path
import re
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent / "lean"
S, S0, U = 10**18, 10**32, 10**6
TOP, OUTER = 2**20, 2**24
MESH_TARGET = 177 * 10**17


def require(ok, name):
    if not ok:
        raise ValueError(name)


def source(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf8")


def data(name):
    result = [[int(s) for s in row.split()] for row in
              (ROOT / "data" / (name + ".txt")).read_text(encoding="ascii").splitlines()]
    require(all(row and min(row) >= 0 for row in result), "invalid input " + name)
    return result


def ceil(n, d):
    return -(-n // d)


def primes():
    # Use a sieve instead of testing the trial divisors at every prime.
    ok = bytearray(b"\1") * (OUTER + 1)
    for a in range(2, 1 + isqrt(OUTER)):
        if ok[a]:
            ok[a*a::a] = bytearray((OUTER - a*a) // a + 1)
    return (p for p in range(OUTER, 16, -1) if ok[p])


def initial():
    bound = ceil(3*S0, OUTER**2)
    rest, count = [], 0
    for p in primes():
        if p <= TOP:
            rest.append(p)
        else:
            l = p-1
            bound += ceil(11*bound*l*l + 2*S0, l**3)
            count += 1
    require(bound <= MESH_TARGET, "large-prime cubic bound")
    print("Cubic bound at 2^20:", bound, "/", S0, "using", count, "primes", flush=True)
    return rest


def threshold_table():
    grid = source("GridCode").split("def schedule")[1].split("def threshold")[0]
    cuts = [(int(p), int(t)) for p,t in re.findall(r"\((\d+),\s*(\d+)\)", grid)]
    require(cuts == sorted(cuts) and cuts[0] == (11,3), "thresholds")
    return lambda p: (p-1)//3 if p > 10000 else cuts[bisect_right(cuts,(p,TOP))-1][1]


def mesh(width):
    xs = [1] + list(range(1, width))
    step = 1
    while width*step < TOP:
        xs.extend(j*step for j in range(width, 2*width))
        step *= 2
    return xs + [TOP]


def high(xs, values, n):
    if n >= TOP:
        return ceil(values[-1]*n**3, TOP**3)
    i = bisect_right(xs, n)-1
    a, b = xs[i:i+2]
    return ceil(values[i]*(b-n) + values[i+1]*(n-a), b-a)


def low(xs, lo, hi, n):
    i = bisect_right(xs, n) - 1
    if i <= 1:
        return lo[1]
    return lo[i] + (n-xs[i])*max(lo[i]-hi[i-1], 0)//(xs[i]-xs[i-1])


class Step:
    """Geometric mean at one prime. Index 0 duplicates index 1."""
    def __init__(self, xs, p, t, d, hi, lo=None):
        self.xs, self.p, self.t, self.d = xs, p, t, d
        self.hi, self.lo = hi, lo
        require(1 <= t < p-1 and 2*t <= TOP, ("threshold", p))
        require((p-1)*self.upper(t) <= S*p*(p-1-t), ("convexity", p))

    def upper(self, n):
        p, hi, xs = self.p, self.hi, self.xs
        r = 2 * hi[-1] * (self.d + 2)**3
        for j in range(self.d+1, 1, -1):
            a = high(xs, hi, j*n)
            r = max(a, ceil((p-1)*a + r, p))
        return r

    def lower(self, n):
        r = 0
        for j in range(self.d+1, 1, -1):
            a = low(self.xs, self.lo, self.hi, j*n)
            r = ((self.p-1)*a + r)//self.p
        return r

    def next(self, upper):
        vals, mean, rounding = ((self.hi, self.upper, ceil) if upper else
                                 (self.lo, self.lower, int.__floordiv__))
        p, t, l = self.p, self.t, self.p-1
        out = []
        for n, a in zip(self.xs, vals):
            den = p*(l-min(n, t))
            out.append(rounding((den-l)*a + l*mean(n), den) +
                       rounding(S*max(n-t, 0), l-t))
        return out

    def pure(self):
        p, t, l = self.p, self.t, self.p-1
        previous, row = 0, []
        for i in range(1, 53):
            if i >= t:
                a = b = S
                den = l-t
            else:
                a = l * max(0, self.lower(i+1) - high(self.xs, self.hi, i+1))
                b = l * max(0, self.upper(i+1) - low(self.xs, self.lo, self.hi, i+1))
                den = p*(l-i)*(l-i-1)
            row.append(max(0, a//den - previous))
            previous = ceil(b, den)
        return row


def upper_mesh(ps, t):
    xs = mesh(8)
    hi = [ceil(S*MESH_TARGET*n**3, S0) for n in xs]
    for p in ps:
        if p <= 211:
            break
        if p < 10000 and len(xs) == 145:
            ys = mesh(128)
            hi = [high(xs, hi, n) for n in ys]
            xs = ys
        d = 6 if p >= 100000 else (9 if p > 10000 else 16)
        hi = Step(xs, p, t(p), d, hi).next(True)
    caps = list(map(int, source("HighData").split('"')[1].split()))
    require(len(caps) == len(xs) == len(hi) == 1793, "length at 211")
    require(all(u <= v for u,v in zip(hi, caps)), "upper grid")
    # Each proposed slope has to support the graph at all the knots.
    for i, (x, y) in enumerate(zip(xs, caps)):
        m = 0 if i <= 1 else ceil(max(0,y-caps[i-1]), x-xs[i-1])
        require(m*TOP <= 3*caps[-1] and
                all(y + m*(a-x) <= b for a,b in zip(xs,caps)), ("supporting line", i))
    print("Upper grid and supporting lines passed.", flush=True)
    return xs, caps


def recover(rows, hi, lo):
    known = [sum(col) for col in zip(*rows)] if rows else [0]*52
    recovered = rows.copy()
    for i in range(52):
        z = lo[max(1,i)] + lo[i+2] - 2*hi[i+1] - known[i]
        if z > 0:
            recovered.append([0]*i + [z] + [0]*(51-i))
    return recovered


def transfer(u, p, t):
    """Compute integer lower bounds on all retained hinge coefficients.

    Use the prefix sums as slopes, then take differences *after* moving
    each slope. For each column and height, begin with zero slope at zero.
    """
    l = p-1
    slope = list(accumulate(u, initial=0))
    slope += [slope[-1]] * (9*52 + 9 - len(slope))
    den = [p*(l-min(i,t)) for i in range(53)]
    for j in range(5):
        vec = [0]*52
        for k in range(8, max(0,j-1), -1):
            prev = 0
            for i in range(1, 53):
                b = den[i]
                if j:
                    a = l*slope[(k+1)*i + j-1]
                else:
                    a = (b-l)*slope[i] + l*slope[(k+1)*i + k]
                gain = max(0, a//b - prev)
                vec[i-1] = (l*gain + vec[i-1])//p
                prev = ceil(a, b)
        # The omitted smaller k have zero change but still carry probability.
        if j > 1:
            vec = [v//(p**(j-1)) for v in vec]
        yield vec


def phase(ps, threshold, xs, caps):
    lo, hi, held = caps, caps, []
    for p in (q for q in ps if q <= 211):
        t = threshold(p)
        step = Step(xs, p, t, 32, hi, lo)
        pool = [step.pure()]
        for u in recover(held, hi, lo):
            pool.extend(transfer(u, p, t))
        held = sorted(pool, key=lambda v: sum(x//i for i,x in enumerate(v,1)),
                      reverse=True)[:940]
        hi,lo = step.next(True), step.next(False)
    saved_lo, saved_hi, *saved = data("computed17")
    require(hi == saved_hi and lo == saved_lo, "grid intervals at 17")
    retained = [row[:45] for row in recover(held,hi,lo)]
    require(len(saved) == 992 and retained == saved, "transported shapes at 17")
    print("Both grids and all 992 transported rows agree at 17.", flush=True)
    return lo, hi, [row[:25] for row in retained]


def values(row, n):
    v, d, out = 0, 0, [0]
    for j in range(n):
        v += d
        out.append(v)
        if j < len(row):
            d += row[j]
    return out


def compress(old, new, table, n):
    require(len(table) == len(old), "map size")
    require(max(map(len, old+new)) <= n, "compression cutoff")
    incoming = [0]*len(new)
    rhs = [values(r,n)+[sum(r)] for r in new]
    for i, (u, arc) in enumerate(zip(old, table)):
        require(len(arc) % 2 == 0, "incomplete fraction")
        lhs = values(u,n)+[sum(u)]
        pairs = list(zip(arc[::2], arc[1::2]))
        for j,w in pairs:
            incoming[j] += w
        for x,a in enumerate(lhs):
            require(a*S <= sum(rhs[j][x]*w for j,w in pairs), ("replacement", i, x))
    require(max(incoming) <= S, "capacity of receiving shape")


def local(p, m, rate, row, gs, z):
    s, l = sum(row), p-1
    require(len(z) == p and len(gs) == 4 and max(map(len,gs)) <= m, "menu size")
    require(rate[-1]*s <= S*p*sum(gs[0]) and
            all(rate[i]*(l-i)*s <= S*l*sum(gs[0]) for i in range(1,p)) and
            all(rate[-1]*s <= S*p**j*sum(gs[j]) for j in range(1,4)), "terminal slopes")
    f = values(row, 9*m)
    v = [values(r,m) for r in gs]
    for a in range(1,m+1):
        arms = [[], [], [], []]
        for b in range(1,m+1):
            # All three credit curves can be read off one backward sum.
            r = s*b
            for k in range(8,0,-1):
                r = ceil(l*ceil(f[a+k*b]-f[a],k) + r, p)
                if k <= 3:
                    arms[k].append((ceil(r, p**k), v[k][b]))
        for i in range(1,p):
            q = rate[i]
            cost = ceil(q*(l-i)*f[a], S*l)
            for arm in arms[1:]:
                cost += max(0, max(ceil(q*x, S)-y for x,y in arm))
            require(cost <= v[0][a]+z[i], ("local inequality", p,a,i))


def plan(p, m, old, base, step, rates):
    new, profits = data("goods"+str(p)), data("z"+str(p))
    b, factor, spill = step
    l = p-1
    require(len(rates) == p and rates == sorted(rates), "multiplier list")
    require(len(old) == len(profits) and len(new) == 4*len(old)+1, "goods size")
    require(base <= S and rates[-1]*sum(map(sum,old)) <= S*l*p**3*spill, "late labels")
    for i,u in enumerate(old):
        local(p,m,rates,u,new[4*i:4*i+4],profits[i])
    pure = values(new[-1],l)
    require(b+pure[l] >= S, "last pure endpoint")
    for i in range(1,p):
        require(factor*l*p >= rates[i]*(p*(l-i)-l), "unrecorded prices")
        loss = sum(row[i] for row in profits)
        require((S+loss)*S*l <= (b+pure[i])*S*l + rates[i]*(l-i)*(S-base),
                ("pure endpoint",p,i))
    print("Local tests passed at", p, "for", len(old), "incoming rows.", flush=True)
    return new


def residual(p, step, rates, incoming, cap):
    _, factor, spill = step
    require(spill <= cap and factor*p + 32*rates[-1] <= 7*S*p, "coarse propagation")

    @cache
    def charge(n):
        r = 4*cap*n**3*26**3
        for j in range(25,1,-1):
            a = incoming(j*n)
            r = max(a,ceil((p-1)*a + r, p))
        return ceil(factor*incoming(n),S) + ceil(rates[-1]*r,S*p) + spill*n
    return charge


def reserve_test(xs, lo, hi, old, new, steps):
    a = S//100
    require(hi[0] <= a and hi[-1] <= a*TOP**3 and hi[1] <= steps[0][0], "initial cost")
    require(all(y <= a*(x+1)**3 for x,y in zip(xs,hi[1:])), "coarse grid")
    paid = [sum(c) for c in zip(*old)]
    curve = values(paid,25)

    @cache
    def initial_charge(n):
        paid_n = curve[min(n,25)] + max(0,n-25)*sum(paid)
        return max(0, high(xs,hi,n) - lo[1] - paid_n)

    mid = residual(13,steps[1],steps[2],initial_charge,a)
    end = residual(11,steps[3],steps[4],mid,8*a)
    (capital,), extra = data("reserve")
    require(len(extra) == 225 and capital + sum(extra) <= 8*S, "reserve slope")
    j = [capital+x for x in values(extra,226)]
    require(all(end(n) <= j[n] for n in range(1,227)), "reserve")
    base = steps[3][0]
    require(base + sum(map(sum,new)) <= 4*S, "other slopes")
    group = values([sum(c) for c in zip(*new)],160)
    rounded = [0]+[ceil(U*(base+group[n]+j[n]),S) for n in range(1,161)]
    reported = source("DiagonalData").split("#[")[1].split("]")[0]
    require(rounded == list(map(int,reported.split(","))), "diagonal entries")
    require(all(a <= 100*U*n**3 for n,a in enumerate(rounded)), "diagonal maximum")
    print("Reserve through 226 and all 160 diagonal entries passed.", flush=True)
    return rounded


def insert(p, t, bound, prior, n):
    l, d = p-1, p-1-t
    den = d*p**25
    base = (p*d-l)*p**24*prior(n)
    pure = U*max(0,n-t)*p**25
    mixed = sum(l*l*p**(24-j)*prior((j+1)*n) for j in range(1,24))
    tail = 2*l*l*U*bound*(25*n)**3
    return ceil(base + pure + mixed + tail, den)


def nine(rounded):
    def eleven(n):
        return rounded[n] if n <= 160 else 100*U*n**3

    def seven(n):
        return insert(7,2,100,eleven,n)

    a,b = [insert(5,1,400,seven,n) for n in (1,2)]
    require((a,b) == (226234,1724856) and a+b < 2*U, "two branches")
    print("Two-branch gap:", 2*U-a-b, "/", U, flush=True)


def main():
    tm = monotonic()
    ps, t = initial(), threshold_table()
    xs, caps = upper_mesh(ps,t)
    lo, hi, old = phase(ps,t,xs,caps)
    first, last, steps = data("clients"), data("bundles"), data("steps")
    compress(old,first,data("map17"),45)
    second = plan(13,25,first,steps[0][0],steps[1],steps[2])
    third = plan(11,19,second,steps[1][0],steps[3],steps[4])
    compress(third,last,data("map11"),19)
    print("Both compression maps passed.", flush=True)
    nine(reserve_test(xs,lo,hi,old,last,steps))
    print("PASS. Exterior arithmetic and two-branch test.", round(monotonic()-tm,2), "seconds.")


if __name__ == "__main__":
    main()
