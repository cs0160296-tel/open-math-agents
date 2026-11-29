"""Verify an infinite family attaining the four-form covering bound for 18 offsets.

Run with Python and SymPy. The last two forms depend on the endpoint.
The interpolation identity specializes the four-index formula of
González-Jiménez and Xarles, Remark 6, doi:10.1112/S1461157013000259.
This is a covering theorem. It does not imply the central binomial divisibility.
"""
from math import isqrt
from sympy import expand, symbols

x, y = symbols('x y')
# Begin at x=35, y=77, n=51. Multiply y+x*sqrt(5) by a positive norm-one unit.
u, v = 51841, 23184
assert u*u-5*v*v == 1 and (u % 24, v % 24) == (1, 0)
assert 77**2-5*35**2 == -196 and 35**2 == 24*51+1
X, Y = u*x+v*y, 5*v*x+u*y
assert expand(Y**2-5*X**2-(y**2-5*x**2)) == 0
# Thus X stays 35 modulo 24 and grows strictly at each step. At every step
# n=(x^2-1)/24 is integral and y^2=120n-191. These are infinitely many n>=51.
covered = {i for i in range(18) for d,c in ((24,1),(120,-191))
           if (w := d*i+c) >= 0 and isqrt(w)**2 == w}
assert set(range(18))-covered == {8,9,10,11,14,16}

t = symbols('t')
for r, a, b in [(8,1,2),(11,3,5)]:
    # In the local coordinate j=i-r the additional form is C+D*j.
    # With t=n-r, t>a+b, so D>0 (the first two factors are negative).
    assert 51-r > a+b and {r,r+a,r+b}.isdisjoint(covered)
    D = 8*(a+b-t)*(a-b-t)*(a-b+t)
    C = ((a+b-t)**2-4*a*b)**2
    roots = ((a-b)**2-2*(a+b)*t+t**2,
             -3*a**2+2*a*b+2*a*t+b**2-2*b*t+t**2,
             a**2+2*a*b-2*a*t-3*b**2+2*b*t+t**2,
             -(a-b)**2-2*(a+b)*t+3*t**2)
    for j,z in zip((0,a,b,t),roots):
        assert expand(C+D*j-z**2) == 0
    covered.update((r,r+a,r+b))
assert covered == set(range(18))
print('Verified the recurrence invariant and both polynomial interpolations.')
