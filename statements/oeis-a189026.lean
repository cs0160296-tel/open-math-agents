import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Defs

/-!
# OEIS A189026: Prime counts in square-root-length intervals

Source: https://oeis.org/A189026
Credit: @cs0160296-tel
-/

namespace OMA.S_oeis_a189026

/-- Count primes in `(x - √x, x]` for a natural-number cutoff `x`, as in
OEIS A189024. Since `p ≤ x`, the strict lower endpoint is equivalent to
`(x - p)^2 < x`. -/
def intervalPrimeCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (x - p) ^ 2 < x).card

/-- For each positive `n`, the least cutoff beyond which the interval always
contains at least `n` primes exists and is itself prime. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ a : ℕ, a.Prime ∧
      IsLeast {y : ℕ | ∀ x : ℕ, y ≤ x → n ≤ intervalPrimeCount x} a := by
  sorry

end OMA.S_oeis_a189026
