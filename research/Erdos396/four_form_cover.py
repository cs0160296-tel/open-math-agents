"""A four-form cover of 18 offsets with a common square endpoint.

Together with square_cover_certificate.py this proves the minimum number
of positive-slope integer affine forms for this covering task is four.
The endpoint 22 fails the binomial-divisibility test at the prime 11.
"""
from math import comb, isqrt, prod

n = 22
forms = [(24, 1), (40, -151), (15, -41), (40, -351)]
covered = set()
for slope, constant in forms:
    value = slope*n + constant
    root = isqrt(value)
    assert root*root == value
    offsets = []
    for i in range(18):
        t = slope*i + constant
        if t >= 0 and isqrt(t)**2 == t:
            r = isqrt(t)
            assert slope*(n-i) == (root-r)*(root+r)
            offsets.append(i)
    print(slope, constant, root, offsets)
    covered.update(offsets)
assert covered == set(range(18))
assert prod(range(n-17, n+1)) % (11**2) == 0 and comb(2*n,n) % 11 != 0
