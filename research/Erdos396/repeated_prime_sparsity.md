# A uniform bound on small-prime and repeated-prime failures

Let $w,r\ge1$ be integers. Write

$$
W_w(n)=\prod_{i=0}^{w-1}(n-i),\qquad B(n)=\binom{2n}{n},\qquad
\lambda=\lceil\log_2 w\rceil,
$$

and put $P=2^{r+\lambda+2}$, $a=2r+2\lambda+5$, and $L=4(4r+3\lambda+w+10)$.
If $X\ge P^L$, fewer than $X/2^r$ integers $w\le n<X$ have a prime $p$ with

$$
v_p(B(n))<v_p(W_w(n)),\qquad
p\le P\quad\text{or}\quad v_p(W_w(n))\ge2.
$$

For fixed $w$ the threshold is $2^{O_w(r^2)}$. At $w=1$ this gives a quantitative version of the repeated-prime sparsity step proposed in the project. The earlier formalization uses a threshold of $2^{32r^3}$ for its uniform estimate. [Prior proof](https://github.com/lefttosolve2/open-math-agents/pull/91016)

The Lean 4.33.1 proof is in [WindowSparsity.lean](WindowSparsity.lean), with digit estimates in [DigitWeights.lean](DigitWeights.lean). The main theorem depends on propext, Classical.choice, and Quot.sound.

## Proof

For $p>P>w$, at most one member of the window is divisible by $p$. A repeated occurrence in the product therefore requires $p^2\mid n-i$ for some $0\le i<w$. For each $i$ there are at most $X/p^2$ positive multiples in the required range. Since

$$
\sum_{m>P}\frac1{m^2}\le
\sum_{m>P}\left(\frac1{m-1}-\frac1m\right)=\frac1P,
$$

this case contributes at most $wX/P\le X\,2^{-r-2}$. [Square-sieve argument by @physbuzz](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R1.H2.R1.H2.R3.lean)

For $p\le P$, first discard the windows with $p^a\mid n-i$ for some offset $i$. They contribute at most $wPX/2^a\le X\,2^{-r-3}$. In each remaining window, let $v=\max_i v_p(n-i)<a$. For every $1\le j\le v$, the window contains at most $1+\lfloor (w-1)/p^j\rfloor$ multiples of $p^j$. It follows that

$$
v_p(W_w(n))\le v+\sum_{j=1}^{v}(w-1)/p^j
\le v+(w-1)/(p-1)<a+w.
$$

The Lean proof gets the needed bound $v+(w-1)$ by comparing the other valuations with the distances from an offset of maximal valuation. These distances multiply to the product of two factorials.

In the first $L$ base-$p$ digits of $n$, call a digit $b$ high if $2b\ge p$. Every high digit forces a distinct carry when adding $n+n$ in base $p$. By Kummer's theorem, a remaining deficient window has fewer than $t=a+w$ high digits. The number $h=\lfloor p/2\rfloor$ of possible high digits is at least $p/3$. For one complete block of residues modulo $p^L$, weight a residue with $H$ high digits by $2^{L-H}$. The sum of weights is $(2p-h)^L$, because each high digit contributes weight $1$ and each other digit weight $2$. Every residue with fewer than $t$ high digits contributes at least $2^{L-t}$. The number of these residues is at most

$$
2^t(p-h/2)^L \le p^L 2^t(5/6)^L.
$$

Each residue has at most $2X/p^L$ representatives below $X$, since $p^L\le X$. Across all $p\le P$, the deficient windows in this case number at most

$$
2XP\,2^t(5/6)^L \le 2XP\,2^{t-L/4} = X\,2^{-r-2},
$$

using $(5/6)^4<1/2$. The three bounds sum to $5X\,2^{-r}/8$. The remaining obstruction is a prime $p>P$ that divides the window exactly once and has zero carries.
