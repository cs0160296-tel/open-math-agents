"""Run the existing quadratic test after a deterministic native prefilter."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import ctypes
import functools
import json
from math import gcd
from pathlib import Path
from width19 import CENTER, test

BLOCK_WIDTH = 6000
ORIGIN = CENTER // BLOCK_WIDTH * BLOCK_WIDTH

@functools.lru_cache
def load_prefilter(library_path):
    library = ctypes.CDLL(str(library_path))
    function = library.candidate_roots
    function.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    function.restype = ctypes.c_size_t
    return function

def prefilt(lo, library_path):
    if not 30 <= lo < 1 << 60:
        raise ValueError("Block falls outside native arithmetic bounds")
    roots = (ctypes.c_uint64 * BLOCK_WIDTH)()
    size = load_prefilter(library_path)(lo, roots)
    return roots[:size]

def block(task):
    lo, library_path = task
    roots = prefilt(lo, library_path)
    assert all(lo <= x < lo + BLOCK_WIDTH and gcd(x, 6) == 1 for x in roots)
    assert 0 <= len(roots) <= 2000
    hits = [(x*x+23)//24 for x in roots if test(x, 19)]
    return [lo,lo+BLOCK_WIDTH,2000,hits]

def start_of(index):
    offset = index//2 if index%2 == 0 else -(index+1)//2
    return ORIGIN + BLOCK_WIDTH*offset

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("prefilter", type=Path)
    parser.add_argument("--start-block", type=int, required=True)
    parser.add_argument("--blocks", type=int, default=10000)
    parser.add_argument("--workers", type=int, default=5)
    args = parser.parse_args()
    if args.start_block < 0 or args.blocks < 1:
        parser.error("expected a nonnegative first block and positive block count")
    assert test(CENTER,18) and not test(CENTER,19)
    seen = set()
    if args.receipt.exists():
        for line in args.receipt.read_text().splitlines():
            lo,hi,count,hits = json.loads(line)
            if hits:
                raise SystemExit("Recorded candidate requires verification")
            seen.add(lo)
    lib = args.prefilter.resolve(strict=True)
    starts = (start_of(i) for i in range(args.start_block,args.start_block+args.blocks))
    jobs = ((lo,lib) for lo in starts if lo not in seen)
    with ProcessPoolExecutor(args.workers) as pool, args.receipt.open("a",buffering=1) as output:
        for row in pool.map(block,jobs,chunksize=4):
            output.write(json.dumps(row)+"\n")
            if row[3]:
                print(row,flush=True)
                break

if __name__ == "__main__":
    main()
