"""Search three shifted quadratic families with the same split-prime filter.

The examined endpoints are (x^2+23)/24 + shift for shift in {-1,1,2}.
For a split term m=(x^2+23)/24-i, either linear factor can supply a prime
p>10000 dividing m. Every examined endpoint has this term at an offset from
0 to 18. Since p divides m and twice the offset is less than p, the floors of
n/p^j and 2n/p^j agree with the corresponding floors for m, for every j>=1.
Thus a zero-carry obstruction from the shared prefilter applies to all shifts.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from width19 import test
from width19_accelerated import BLOCK_WIDTH, prefilt, start_of

SHIFTS = (-1, 1, 2)

def block(job):
    lo, library = job
    kept = prefilt(lo, library)
    witnesses = []
    for x in kept:
        base = (x*x+23)//24
        for shift in SHIFTS:
            if test(x,19,shift):
                witnesses.append({"root":x,"shift":shift,"endpoint":base+shift})
    return [lo, lo+BLOCK_WIDTH, 2000*len(SHIFTS), witnesses]

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipt",type=Path)
    cli.add_argument("prefilter",type=Path)
    cli.add_argument("--start-block",type=int,required=True)
    cli.add_argument("--blocks",type=int,required=True)
    cli.add_argument("--workers",type=int,default=2)
    args=cli.parse_args()
    if args.start_block < 0 or args.blocks < 1:
        cli.error("expected a nonnegative first block and positive block count")
    library = args.prefilter.resolve(strict=True)
    with ProcessPoolExecutor(args.workers) as pool,args.receipt.open("x",buffering=1) as output:
        jobs=((start_of(i),library) for i in range(args.start_block,args.start_block+args.blocks))
        for row in pool.map(block,jobs,chunksize=4):
            output.write(json.dumps(row)+"\n")
            if row[3]:
                print(row,flush=True)
                pool.shutdown(wait=False,cancel_futures=True)
                break

if __name__ == "__main__":
    main()
