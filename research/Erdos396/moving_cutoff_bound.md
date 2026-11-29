# Exponential decay for failures below a moving prime cutoff

For integers $w\ge1$ and $d\ge2$, let $\lambda=\lceil\log_2 w\rceil$ and

$$
T(w,d)=2^{4(d+\lambda+2)(4d+3\lambda+w+10)}.
$$

If $X\ge T(w,d)$, at most $14w\,2^{-d}X$ integers $w\le n<X$ have
a prime $p\le X^{1/d}$ with

$$
v_p\left(\binom{2n}{n}\right)<v_p\left(\prod_{0\le i<w}(n-i)\right).
$$

The same bound applies if the exceptional set also includes failures at
primes of any size with valuation at least two in the falling factorial.

The proof combines the weighted digit estimate in [WindowSparsity.lean](WindowSparsity.lean)
with a factorial bound for the prime sum. Existing approaches to the project's
width-18 moving-cutoff step also use a factorial bound. [Prior proof](https://github.com/lefttosolve2/open-math-agents/pull/80830)

## Proof

Put $P=2^{d+\lambda+2}$. The bound in
[repeated_prime_sparsity.md](repeated_prime_sparsity.md) accounts for failures
at $p\le P$ and at primes repeated in the falling factorial. Its
exceptional set has size at most $5X/2^{d+3}$. Every remaining failure has
zero carries in base $p$ and satisfies $p\mid n-i$ for an offset $i<w$,
where $P<p\le X^{1/d}$. Since $p>w$, the first digit is $i$.

Fix such a prime and offset. Put $D=\lfloor\log_p X\rfloor\ge d$ and
$\rho_p=\lceil p/2\rceil/p$. Among the $p^D$ residues, fixing the first
digit and requiring all the next $D-1$ digits to be low leaves at most
$\lceil p/2\rceil^{D-1}$ residues. This is necessary because a digit
$b$ with $2b\ge p$ forces a carry. Since $p^D\le X$, each residue
occurs at most $2X/p^D$ times. Hence the count for this prime and offset
is at most $2X\rho_p^{D-1}/p$.

For $p\ge2$ we have $\rho_p\le2/3$. The sequence
$(D+1)\rho_p^{D-1}$ is nonincreasing for $D\ge1$, by the ratio of
successive terms. It follows that

$$
\rho_p^{D-1}
\le \frac{(d+1)\rho_p^{d-1}}{D+1}
\le (d+1)\rho_p^{d-1}\frac{\log p}{\log X}.
$$

Also $p>P\ge16(d-1)$, since $2^{d-2}\ge d-1$ for $d\ge2$.
The binomial theorem and a geometric sum give
$(1+1/p)^{d-1}\le (1-(d-1)/p)^{-1}\le16/15$.
Thus $\rho_p^{d-1}\le (16/15)2^{1-d}$.

For any integer $Y\ge2$, use the contribution of the first power of
each prime to $\log(Y!)$. This yields

$$
\frac{Y}{2}\sum_{p\le Y}\frac{\log p}{p}
\le \sum_{p\le Y}\left\lfloor\frac Yp\right\rfloor\log p
\le\log(Y!)\le Y\log Y.
$$

Taking $Y=\lfloor X^{1/d}\rfloor$ shows that the prime sum is at most
$2\log X/d$. Summing the counts over primes and offsets gives the
bound $(128/15)wX(d+1)/(2^d d)$.
Adding $5X/2^{d+3}$ gives the claimed bound of $14wX/2^d$.

For width 18 and $d\ge12$, the sharper coefficient before rounding is
at most $(128/15)\cdot18\cdot(13/12)+5/8<168$. This meets the
project's budget $X/(2d)$ for $d\ge12$, since $336d\le2^d$ there.
The simple prime divisors above $X^{1/d}$ still require a separate carry argument.
