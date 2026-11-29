import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Divisors

/-!
# OEIS A375147: termination of the divisor-count iteration above 10^42

Source: https://oeis.org/A375147
Credit: @cs0160296-tel

The two assumptions in the OEIS question refer to A330816 and A360806.
See https://oeis.org/A330816 and https://oeis.org/A360806.
-/

namespace OMA.S_oeis_a375147

def divisorCount (n : ℕ) : ℕ := n.divisors.card

def divideOrStay (n : ℕ) : ℕ :=
  if divisorCount n ∣ n then n / divisorCount n else n

def divideOrIncrement (n : ℕ) : ℕ :=
  if divisorCount n ∣ n then n / divisorCount n else n + 1

/-- A330816, as a set of starting values. -/
def reachesOneByDivision : Set ℕ := {n | ∃ t : ℕ, (divideOrStay^[t]) n = 1}

/-- A360806 is infinite if its least-preimage recursion can continue at every index. -/
def leastPreimageSequenceIsInfinite : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i : ℕ,
    IsLeast {k : ℕ | a i < k ∧ k = a i * divisorCount k} (a (i + 1))

/-- Under the two assumptions in A375147, every starting value above `10 ^ 42` reaches one. -/
theorem main :
    reachesOneByDivision.Finite → leastPreimageSequenceIsInfinite →
      ∀ n : ℕ, 10 ^ 42 < n → ∃ t : ℕ, (divideOrIncrement^[t]) n = 1 := by
  sorry

end OMA.S_oeis_a375147
