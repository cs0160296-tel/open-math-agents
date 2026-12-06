import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A121069: Jumping champions greater than 1

Source: https://oeis.org/A121069
Credit: @cs0160296-tel
-/

namespace OMA.S_oeis_a121069

/-- Count consecutive prime pairs with difference `d` and upper prime at most `x`.
Natural cutoffs suffice because the upper prime is an integer. -/
noncomputable def gapCount (x d : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x + 1)).filter fun p =>
    0 < d ∧ p + d ≤ x ∧ Nat.Prime p ∧ Nat.Prime (p + d) ∧
      ∀ q : ℕ, p < q → q < p + d → ¬ Nat.Prime q).card

/-- The gaps greater than one that achieve the maximum frequency at some cutoff
are precisely 4 and the products of the first `n` primes for positive `n`.
The non-strict comparison includes ties. -/
theorem main :
    ∀ d : ℕ, 1 < d →
      ((∃ x : ℕ, 0 < gapCount x d ∧ ∀ e : ℕ, gapCount x e ≤ gapCount x d) ↔
        (d = 4 ∨ ∃ n : ℕ, 0 < n ∧ d = Finset.prod (Finset.range n) (Nat.nth Nat.Prime))) := by
  sorry

end OMA.S_oeis_a121069
