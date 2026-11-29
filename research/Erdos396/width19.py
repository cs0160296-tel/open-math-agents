"""Search the quadratic family of the verified 18-factor witness for length 19."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from flint import fmpz
from concurrent.futures import ProcessPoolExecutor
import argparse, json, pathlib

WITNESS = 70020105129170771310930252
CENTER = isqrt(24*WITNESS-23)
assert CENTER*CENTER == 24*WITNESS-23
SPLIT = [i for i in range(19) if 24*i>=23 and isqrt(24*i-23)**2==24*i-23]

@lru_cache(8192)
def factors(x):
    fs = fmpz(x).factor()
    assert prod(int(p)**e for p,e in fs)==x
    return Counter({int(p):e for p,e in fs})

def carries(n,p):
    q=p; total=0
    while q<=2*n:
        total+=2*(n%q)>=q
        q*=p
    return total

def test(x,width,shift=0):
    base=(x*x+23)//24
    n=base+shift
    demand=Counter()
    indices=range(-shift,width-shift)
    split=[i for i in SPLIT if i in indices]
    order=split+[i for i in indices if i not in split]
    for i in order:
        if i in split:
            s=isqrt(24*i-23)
            row=factors(x-s)+factors(x+s)
            row.subtract({2:3,3:1})
        else:
            row=factors(base-i)
        for p,e in row.items():
            assert e>=0
            if not e:continue
            demand[p]+=e
            if demand[p]>carries(n,p):return False
    return True

def block(lo):
    ns=[x for x in range(lo,lo+6000) if gcd(x,6)==1]
    hits=[(x*x+23)//24 for x in ns if test(x,19)]
    return [lo,lo+6000,len(ns),hits]

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('receipt',type=pathlib.Path)
    parser.add_argument('--blocks',type=int,default=2000)
    parser.add_argument('--start-block',type=int,default=0)
    parser.add_argument('--workers',type=int,default=4)
    a=parser.parse_args()
    assert test(CENTER,18) and not test(CENTER,19)
    for x in [25,29,31,35,37]:
        n=(x*x+23)//24
        from math import comb
        assert test(x,19)==(comb(2*n,n)%prod(range(n-18,n+1))==0)
    seen=set()
    if a.receipt.exists():
        for line in a.receipt.read_text().splitlines():
            lo,hi,count,hits=json.loads(line)
            if hits:raise SystemExit('Recorded candidate requires verification.')
            seen.add(lo)
    lo0=CENTER//6000*6000
    los=[lo0+(k//2 if k%2==0 else -(k+1)//2)*6000 for k in range(a.start_block,a.start_block+a.blocks)]
    with ProcessPoolExecutor(a.workers) as pool,a.receipt.open('a',buffering=1) as f:
        for row in pool.map(block,[lo for lo in los if lo not in seen]):
            f.write(json.dumps(row)+'\n')
            if row[3]:print(row,flush=True);break
