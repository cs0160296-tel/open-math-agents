# Quadratic search for 19 factors in Erdős 396

The search tests $n=(x^2+23)/24$ for positive $x$ coprime to 6.
The published 18-factor witness in [PR 58665](https://github.com/lefttosolve2/open-math-agents/pull/58665) lies in this family. The block receipts specify the root interval and the exact number of candidates checked.

The original `width19.py` can replay every block directly with Python and python-flint 0.9.0. The faster runner uses the same Python valuation test after a deterministic rejection step. For a split offset $i$, put $s^2=24i-23$. Then $24(n-i)=(x-s)(x+s)$. If a verified prime $p>3$ divides either linear factor, it must divide $n-i$. Kummer's theorem then makes a zero carry count a certificate of failure. The native code finds such primes by removing small factors of the linear terms and testing primality of the remaining cofactor with FLINT's word-size `n_is_prime`. Even if the cofactor is composite or has enough carries, the Python test still checks all remaining divisibility conditions. [FLINT primality documentation](https://flintlib.org/doc/ulong_extras/is_prime.html)

For the Linux x86-64 python-flint 0.9.0 wheel, run from this directory.

```sh
python -m pip install --target deps python-flint==0.9.0
FLINT_LIB_DIR="$PWD/deps/python_flint.libs"
g++ -std=c++17 -O3 -fPIC -shared split_prefilter.cpp \
    "$FLINT_LIB_DIR"/libflint-*.so* -Wl,-rpath,"$FLINT_LIB_DIR" -o split_prefilter.so
PYTHONPATH=deps python width19_accelerated.py batch.jsonl split_prefilter.so \
    --start-block 24332 --blocks 20000
```

Use the first unchecked block from `width19_checkpoint.json` when extending coverage. The example replays the start of the accelerated portion.
