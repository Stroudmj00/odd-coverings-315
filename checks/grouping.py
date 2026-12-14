"""Diagnostic at one fixed vertex, giving each hinge a separate maximum.

This is an ablation of the upper bound. It is not needed to prove the
theorem. Multiplying the price numerators by a common denominator makes
every ceiling in the vertex calculation exact.
"""
from fractions import Fraction
from math import lcm
from vertices import LAYOUTS, WEIGHTS, S, rows, profiles, sum_maxima, vertex_data, require


def main():
    bundles = rows("bundles")
    (capital,), reserve = rows("reserve")
    z = rows("steps")[3][0] + capital
    # layout 9 is (1,2,1), with (u,r,d,eta) = (1,1,2,1).
    w = WEIGHTS[9]
    span, vertices = vertex_data(LAYOUTS[9],w,1)
    point, = [v for v in vertices if v[0] == (1,2,1)]
    target = (S-z)*point[1]
    allowance = 1800*(S//40000)*sum(w)

    # For D=1,...,18 we have q <= 225 in the reward, and D(D-1)
    # divides lcm(1,...,18)^2 for D>=2. A single scale thus removes
    # all the finite upward roundings, before any maxima are taken.
    den = 6 * 3**225 * 5**18 * lcm(*range(1,19))**2
    require(len(reserve) == 225 and max(map(len,bundles)) <= 225, "cutoff")
    common = [[(t, c*den) for t,c in enumerate(row,1) if c] for row in bundles]
    common += [[(t, c*den)] for t,c in enumerate(reserve,1) if c]
    # Positive homogeneity allows us to coalesce all copies of a
    # particular single hinge after separating the group maxima.
    coeff = [0]*226
    for row in common:
        for t,c in row:
            coeff[t] += c
    separate = [[(t,c)] for t,c in enumerate(coeff) if c]

    def ratio(terms):
        bill, = sum_maxima((profiles(v) for v in terms if v), w, span, [point])
        return Fraction(bill, den*target)

    kept = ratio(common)
    split = ratio(separate)
    extra = Fraction(allowance,target)
    require(kept + extra < 1 < split, "the comparison at this vertex")
    print("Exact ratios at (layout,u,r,d,eta) = (9,1,1,2,1)")
    for what, value in [("Common", kept), ("Separate", split), ("Tail", extra)]:
        print(what, value)
        a = value*10**9
        print("In billionths, floor and ceiling", a.numerator//a.denominator,
              -(-a.numerator//a.denominator))
    print("PASS. The separated upper bound exceeds the threshold even before the tail.")


if __name__ == "__main__":
    main()
