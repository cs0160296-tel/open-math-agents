import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# OEIS A094846: Class numbers at record discriminants

Source: https://oeis.org/A094846
Credit: @cs0160296-tel
-/

namespace OMA.S_oeis_a094846

/-- Candidates for A001986 at index `n`, for `n ≥ 1`. The `n`-th odd prime
is the prime of zero-based index `n` among all primes. The Jacobi symbol
equals the Legendre symbol here because its denominator is prime. -/
def candidate (n d : ℕ) : Prop :=
  d.Prime ∧ d % 8 = 3 ∧
    ∀ q : ℕ, q.Prime → 2 < q → q ≤ Nat.nth Nat.Prime n → jacobiSym (-(d : ℤ)) q = -1

/-- A001986 is nondecreasing because its candidate sets are nested. Its record
discriminant magnitudes A094845 are therefore its distinct values in order. -/
def isRecordDiscriminant (d : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsLeast {e : ℕ | candidate n e} d

/-- For the fundamental discriminant `-d`, its class number counts primitive
reduced positive definite integral binary quadratic forms of discriminant `-d`.
The nonnegative middle coefficient on the boundary selects one representative. -/
noncomputable def classNumber (d : ℕ) : ℕ :=
  {t : ℤ × ℤ × ℤ | let (a, b, c) := t
    0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧
      ((b = -a ∨ b = a ∨ a = c) → 0 ≤ b) ∧
      Int.gcd a (Int.gcd b c : ℤ) = 1 ∧ b ^ 2 - 4 * a * c = -(d : ℤ)}.ncard

/-- The class numbers at the one-based record indices 4 and later strictly
increase. The positive entries of A094845 are magnitudes of discriminants. -/
theorem main :
    ∀ i j : ℕ, 4 ≤ i → i < j →
      classNumber (Nat.nth isRecordDiscriminant (i - 1)) <
        classNumber (Nat.nth isRecordDiscriminant (j - 1)) := by
  sorry

end OMA.S_oeis_a094846
