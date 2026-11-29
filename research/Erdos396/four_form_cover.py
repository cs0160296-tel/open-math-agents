"""Four positive-slope integer affine forms cover 19 offsets at a common endpoint.

Three such forms already fail on the first 18 offsets; see square_cover_certificate.py.
Hence four is minimal for both window lengths. This endpoint witnesses the
covering statement; its width-19 central binomial divisibility fails.
"""
from math import comb, isqrt, prod

n = 51
forms = [(24, 1), (120, -191), (120, -791), (264, -2015)]
covered = set()
for slope, constant in forms:
    value = slope*n + constant
    root = isqrt(value)
    assert root*root == value
    offsets = []
    for i in range(19):
        t = slope*i + constant
        if t >= 0 and isqrt(t)**2 == t:
            r = isqrt(t)
            assert slope*(n-i) == (root-r)*(root+r)
            offsets.append(i)
    print(slope, constant, root, offsets)
    covered.update(offsets)
assert covered == set(range(19))
assert comb(2*n, n) % prod(range(n-18,n+1)) != 0
