"""Independent small-cube checks with integers. Run with Python 3.10 or later."""
from itertools import product
from fractions import Fraction
from math import comb


def transform(v):
    a = list(v)
    h = 1
    while h < len(a):
        for base in range(0, len(a), 2*h):
            for j in range(base, base+h):
                x, y = a[j], a[j+h]
                a[j], a[j+h] = x+y, x-y
        h *= 2
    return a


def degree(d, neg, k):
    return sum((-1)**j * comb(neg, j) * comb(d-neg, k-j)
               for j in range(k+1))


def row(d, m, den, r, neg):
    # alpha = 1/den. Build by counting subsets, without the recurrence.
    terms = [degree(d, neg, j) for j in range(d+1)]
    assert terms[0] == 1
    for j in range(1, d):
        assert (j+1)*terms[j+1] == (d-2*neg)*terms[j] - (d-j+1)*terms[j-1]
    P = (den-1)**neg * (den+1)**(d-neg)
    assert sum(den**(d-j)*v for j, v in enumerate(terms)) == P
    f = r*den**d + P - sum(den**(d-j)*terms[j] for j in range(m+1))
    assert 2*f >= P
    return f


def tiny(d, m, den):
    # Deliberately smaller than the asymptotic family. Verify the pointwise
    # inequality separately before using any probability calculation.
    r = 2
    n = 1 << d
    size = n*n
    Q = r*den**d
    f = [row(d, m, den, r, j) for j in range(d+1)]
    w = [f[s.bit_count()] for s in range(n)]
    full = [x*y for y in w for x in w]
    assert sum(full) == Q**r * size
    walsh = transform(full)
    def predicted(s):
        j = s.bit_count()
        return Q if not j else 0 if j <= m else den**(d-j)
    for j, a in enumerate(walsh):
        assert a == size * predicted(j % n) * predicted(j // n)
    peak = max(abs(x) for x in walsh[1:])
    assert peak * r * den**(m+1) == walsh[0]
    # Best of zero and two block centres under the unshifted instance.
    gain = [2*den*(d-2*j.bit_count())-d for j in range(n)]
    best = sum(v * max(0, gain[j % n], gain[j // n])
               for j, v in enumerate(full))
    assert 4*best >= d*walsh[0]
    print(f"D={d}, m={m}, denominator={den}, cube={size}, "
          f"max coefficient={Fraction(peak, walsh[0])}, "
          f"gain/energy={Fraction(best, d*walsh[0])}")
    if size > 1024:
        return
    # Raw adaptive runs, using the answer to the first query as a branch.
    tests = [[(j % n).bit_count() <= i for j in range(size)] for i in (0, 1, 2)]
    tests += [[(j & mask).bit_count() % 2 == 0 for j in range(size)]
              for mask in (1, n-1, 3*n-1)]
    tests = [[2*int(x)-1 for x in t] for t in tests]
    J = walsh[0]
    tau = Fraction(1, 13)
    def transcript(u):
        out = []
        for i in [0, 5, 2]:
            idx = i if not out or out[-1] <= 0 else (i+1) % len(tests)
            v = tests[idx]
            ref = Fraction(sum(v), size)
            actual = ref if u is None else Fraction(sum(
                x*full[j ^ u] for j, x in enumerate(v)), J)
            ans = ref if abs(actual-ref) <= tau else actual
            assert abs(ans-actual) <= tau
            out.append(ans)
        return out
    null = transcript(None)
    divergence = sum(transcript(u) != null for u in range(size))
    assert Fraction(divergence, size) <= 3*(Fraction(peak, J)/tau)**2
    print("  differing transcripts", divergence, "of", size)
    # A direct average over all shifts on three prescribed observation
    # characters tests the same-hidden-mask condition of the low-degree bound.
    for a, b, c in product((0, 1, n-1, (n-1)*n, size-1), repeat=3):
        num = 0
        for u in range(size):
            def value(h):
                return walsh[h] * (-1)**((h & u).bit_count())
            num += value(a)*value(b)*value(c)
        assert num == (0 if a ^ b ^ c else size*walsh[a]*walsh[b]*walsh[c])


def scales():
    for m in range(7, 82, 2):
        r = 2**(4*m*m)
        d = r**4
        D = r**3
        B = 2**m
        den = 2**(6*m*m-m)
        assert 16 <= B*B == D//den**2 and D == B*B*den**2
        assert den >= 2 and den**4 >= d
        assert (m+1)*(7*B*B)**m <= r
        q = (m-7)//8
        # Scale the two terms of the failure probability by d.
        assert d*((d**q)**3 * (B*B)**2 + (8*d)**2) <= (
            2*(r*den**(m+1)*B*B)**2)
    print("38 integer parameter checks passed")


if __name__ == "__main__":
    for args in ((4, 1, 2), (5, 3, 4), (7, 3, 5), (9, 5, 7)):
        tiny(*args)
    scales()
