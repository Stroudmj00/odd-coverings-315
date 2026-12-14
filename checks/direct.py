"""Direct audit of the tightest comparison in Section 7.4.

This script fixes one vertex, enumerates all 50 x 50 choices for every
partner and every price, and rounds as in Section 7.3. It shares no
routines with the other checks. All five-cell sizes are scaled by 1800.
"""
from pathlib import Path
from itertools import product


def inputs(name):
    path = Path(__file__).resolve().parent.parent/"lean"/"data"/(name+".txt")
    return [list(map(int,s.split())) for s in path.read_text(encoding="ascii").splitlines()]


def ceil(n,d):
    return (n+d-1)//d


# Layout (a,b,c) = (1,2,1), (u,r,d,eta) = (1,1,2,1).
# In this case s = (1,1/2,1,1,1) and A = (3/4,3/4,1/4,1/2,1/2).
WEIGHT = (99281,125755,92943,91008,91011)
H = (1350,450,450,900,900)
F = (990,270,90,540,540)
K = (990,990,90,540,540)
SPAN = (1800,900,1800,1800,1800)
CELLS = range(5)
LEVELS = range(1,4)
CHOICES = [tuple(1 + (i in root) + (i == cell) for i in CELLS)
           for root,cell in product(((0,1), (2,3,4)),CELLS)]


def price(coeff):
    u = [(t,c) for t,c in enumerate(coeff,1) if c]

    def cost(d,n):
        v, r = 0, 0
        for t,c in u:
            v += c * max(0,n-t)
            q, left = divmod(max(0,t-n),d)
            r += ceil(c*(3*d-2*left),6*3**q)
        return v,r

    start = {n:cost(1,n) for n in LEVELS}
    unit = {}
    for d,x,y in product(range(2,19), LEVELS, LEVELS):
        value, bonus = cost(d,x+(d-1)*y)
        unit[d,x,y] = (ceil(4*value, 5**d*(d-1)),
                       1800*ceil(4*bonus, 5**d*(d-1)*d),
                       1800*ceil(4*bonus, 5**d*d))
    result = 0
    for a in CHOICES:
        first = sum(WEIGHT[i]*F[i]*start[a[i]][0] for i in CELLS)
        best = [[0]*5 for _ in range(18)]
        for b in CHOICES:
            # For every pair (e,g), accumulate the entire score for all
            # depths above j, then compare this partner with the others.
            joint = [[0]*5 for _ in CELLS]
            for j in range(17,0,-1):
                v = [unit[j+1,x,y] for x,y in zip(a,b)]
                common = sum(WEIGHT[i]*SPAN[i]*v[i][0] for i in CELLS)
                for e in CELLS:
                    row = joint[e]
                    fixed = common + WEIGHT[e]*v[e][1]
                    for g in CELLS:
                        row[g] += fixed + WEIGHT[g]*v[g][2]
                        if row[g] > best[j][e]:
                            best[j][e] = row[g]
        for e in CELLS:
            score = first + WEIGHT[e]*K[e]*start[a[e]][1]
            score += sum(by_cell[e] for by_cell in best)
            result = max(result,score)
    return result


def main():
    s = 10**18
    bundles = inputs("bundles")
    (capital,), reserve = inputs("reserve")
    if len(bundles) != 270 or len(reserve) != 225:
        raise ValueError("Wrong price dimensions")
    terms = bundles + [[0]*i+[c] for i,c in enumerate(reserve)]
    lhs = sum(price(u) for u in terms) + 1800*(s//40000)*sum(WEIGHT)
    z = inputs("steps")[3][0] + capital
    rhs = (s-z)*sum(w*h for w,h in zip(WEIGHT,H))
    if (lhs,rhs) != (392743002259694835090263790,393771212561172890779253100):
        raise ValueError((lhs,rhs))
    print("Evaluated", len(terms)*17*50**2, "paired choices at the tightest vertex.")
    print("PASS.", lhs, "<", rhs)


if __name__ == "__main__":
    main()
