import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization

namespace Erdos396ShiftedCarries

open Finset

private theorem div_pow_shift_eq {m p i j : ℕ}
    (hp : 0<p) (hm : p∣m) (hi : i<p) (hj : 0<j) :
    (m+i)/p^j=m/p^j := by
  obtain ⟨a,rfl⟩ := hm
  have h : (p*a+i)/p = (p*a)/p := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_div_cancel_left _ hp]
  rw [show j=(j-1)+1 by omega, pow_succ', ←Nat.div_div_eq_div_mul,
    ←Nat.div_div_eq_div_mul,h]

private theorem carry_iff_floor {m q : ℕ} (hq : 0<q) :
    q ≤ 2 * (m%q) ↔ 2*(m/q) < 2*m/q := by
  rw [two_mul m, Nat.add_div hq, two_mul (m/q), two_mul (m%q)]
  by_cases h : q ≤ m%q+m%q <;> simp [h]

/-- Shifting a positive distance inside the lower half of the first digit
after a multiple of p preserves the entire central binomial valuation. -/
theorem shift_eq {m p i : ℕ} (hp : p.Prime) (hm : p∣m) (hi : 2*i<p) :
    (m+i).centralBinom.factorization p=m.centralBinom.factorization p := by
  classical
  let b := 2*(m+i)+1
  have hlog (x : ℕ) (hx : x≤m+i) : Nat.log p (x+x) < b := by
    have hh := Nat.log_le_self p (x+x)
    dsimp [b]
    omega
  simp only [Nat.centralBinom,two_mul]
  rw [Nat.factorization_choose' hp (hlog _ le_rfl),
    Nat.factorization_choose' hp (hlog _ (by omega : m≤m+i))]
  congr 1
  apply filter_congr
  intro j hj
  have hj' : 0<j := (mem_Ico.mp hj).1
  have hq : 0 < p^j := Nat.pow_pos hp.pos
  have h1 := div_pow_shift_eq hp.pos hm (by omega : i<p) hj'
  have h2 := div_pow_shift_eq hp.pos (dvd_mul_of_dvd_right hm 2) hi hj'
  rw [show 2*m+2*i=2*(m+i) by omega] at h2
  simp only [←two_mul]
  rw [carry_iff_floor hq,carry_iff_floor hq,h1,h2]

end Erdos396ShiftedCarries
#print axioms Erdos396ShiftedCarries.shift_eq
