"""Independent finite checks. Every comparison is over integers or fractions."""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def simplex(n, units, cap):
    for v in product(range(cap+1), repeat=n):
        if sum(v) == units:
            yield v


def scores():
    pairs = misses = groups = 0
    for n in range(2, 5):
        d = 5
        grid = list(simplex(n, d, d))
        for a, c in product(grid, repeat=2):
            p, q = ([Q(x, d) for x in v] for v in (a, c))
            g = dot(p, p)
            reported = dot(p, [2*x-dot(q, q) for x in q])
            gap = sum((x-y)**2 for x, y in zip(p, q))
            assert g-reported == gap and (gap > 0) == (p != q)
            # Both spherical scores are nonnegative, so squaring preserves order.
            assert (g > dot(p, q)**2/dot(q, q)) == (p != q)
            own = prod(x**x for x in a)
            other = prod(y**x for x, y in zip(a, c))
            assert (own > other) == (p != q)
            misses += other == 0
            pairs += 1
        for a, c in product(grid[::3], repeat=2):
            p, q = ([Q(x, d) for x in v] for v in (a, c))
            u = [(x+2*y)/3 for x, y in zip(p, q)]
            loss = lambda r, s: sum((x-y)**2 for x, y in zip(r, s))
            # Two groups, deliberately miscalibrated by interchanging reports.
            direct = 2*dot(p, q)-dot(q, q) + 2*(2*dot(q, p)-dot(p, p))
            assert direct == 3*dot(u, u)+loss(p, u)+2*loss(q, u)-loss(p, q)-2*loss(q, p)
            groups += 1
    print(f"Scores: {pairs} ordered pairs per rule, {misses} log support misses, {groups} calibration identities")


def grids():
    states = hedges = comparisons = optima = 0
    # A hedge a/D has cap 1/m. For weight t/4 compare exp(4D J / b).
    # Include every vertex and, in the smaller boxes, every half-unit hedge.
    for n in range(2, 6):
        for K in range(4):
            for m in range(1, n+1):
                scale = 2 if n <= 4 and K <= 2 else 1
                D = m*scale
                book = list(simplex(n, D, scale))
                hedges += len(book)
                for r in (Q(3, 2), Q(2), Q(3)):
                    best = [Q(0)]*5
                    for x in product(range(K+1), repeat=n):
                        prices = [r**k for k in x]
                        Z = sum(prices)
                        # No profitable unhedged trade. Loss below exp(log n).
                        ratios = [n*v/Z for v in prices]
                        assert min(ratios) <= 1 <= max(ratios) < n
                        if len(set(x)) > 1:
                            assert min(ratios) < 1 < max(ratios)
                        assert sum(ratios) == n
                        states += 1
                        peak = max(x)
                        factor = (Q(n)/Z)**(4*D)
                        # Enumerate every hedge, grouping equal integer dot products.
                        pay = {dot(a, x) for a in book}
                        for t in range(5):
                            for v in pay:
                                obj = factor*r**((4-t)*D*peak+t*v)
                                best[t] = max(best[t], obj)
                            comparisons += len(book)
                    for t in range(5):
                        reduced = max((n/(1+(n-m)*r**(-K)+(m-1)*r**(-j)))**(4*D)
                                      / r**(scale*t*(m-1)*j) for j in range(K+1))
                        assert best[t] == reduced
                        optima += 1
                    assert best[0] == (n/(1+(n-1)*r**(-K)))**(4*D)
                    assert best[4] == (n/(m+(n-m)*r**(-K)))**(4*D)
    print(f"Grid: {states} position cases, {hedges} hedge cases, {comparisons} weighted evaluations, {optima} certified maxima")


def liquidity():
    paths = depth = 0
    for n in range(2, 6):
        for x in product(range(4), repeat=n):
            y = x[1:]+x[:1]
            z = tuple(3-k for k in x)
            def ratio(u, v, i):
                return Q(2)**(v[i]-u[i])*sum(2**k for k in u)/sum(2**k for k in v)
            for i in range(n):
                assert ratio(x, y, i)*ratio(y, z, i) == ratio(x, z, i)
                paths += 1
            # Tick log(2), depths 1/t, common exponent 6.
            values = [(Q(n, sum(2**(t*k) for k in x)))**(6//t) for t in (3, 2, 1)]
            if len(set(x)) == 1:
                assert len(set(values)) == 1
            else:
                assert values[0] < values[1] < values[2]
            depth += 1
    print(f"Markets: {paths} telescoping paths and {depth} three-depth comparisons")


def example():
    # Exact data for the six-outcome illustration. M = exp(L), P = exp(3A).
    values = []
    for j in range(5):
        x = [4, 4-j, 4-j, 0, 0, 0]
        M = Q(6*16, sum(2**k for k in x))
        P = M**3/2**(2*j)
        values.append((M, P))
        print(f"j={j} exp(L)={M} exp(3A)={P}")
    winners = [max(range(5), key=lambda j: values[j][0]**(3*(4-t))*values[j][1]**t)
               for t in range(5)]
    assert winners == [4, 3, 2, 1, 0]
    print("Optimal gap ticks at quarter weights:", *winners)


if __name__ == "__main__":
    scores()
    grids()
    liquidity()
    example()
    print("PASS")
