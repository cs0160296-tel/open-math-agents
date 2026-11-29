"""Verify Salofe's eighteen-factor witness and the obstruction to extending it locally.

Source of the witness: lefttosolve2/open-math-agents PR 58665.
Requires python-flint. No binomial coefficient of astronomical size is formed.
"""
from collections import Counter
from math import prod
from flint import fmpz

n = 70020105129170771310930252

def factorial_valuation(k, p):
    total = 0
    while k:
        k //= p
        total += k
    return total

def binomial_valuation(k, p):
    return factorial_valuation(2*k, p) - 2*factorial_valuation(k, p)

demand = Counter()
for m in range(n-17,n+1):
    factors = [(int(p),e) for p,e in fmpz(m).factor()]
    assert all(fmpz(p).is_prime() for p,_ in factors)
    assert prod(p**e for p,e in factors) == m
    demand.update(dict(factors))
assert all(e <= binomial_valuation(n,p) for p,e in demand.items())

excluded = set()
for m,p in ((n-18,7789946459403533897),(n+1,173808565282829)):
    assert fmpz(p).is_prime() and m % p == 0
    for k in range(m,m+19):
        assert k-18 <= m <= k and binomial_valuation(k,p) == 0
        excluded.add(k)
assert excluded == set(range(n-18,n+20))
print('Verified the width-18 witness and excluded 38 adjacent endpoints at width 19.')
