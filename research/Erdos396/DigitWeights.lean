import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! A finite weighted bound for the base-digit argument in the repeated-prime estimate. -/
namespace Erdos396DigitWeights

open Finset

def highCount {p l : ℕ} (digits : Fin l → Fin p) : ℕ :=
  ∑ j, if p ≤ 2 * (digits j : ℕ) then 1 else 0

def digitWeight {p : ℕ} (d : Fin p) : ℕ :=
  if p ≤ 2 * (d : ℕ) then 1 else 2

theorem digitWeight_prod {p l : ℕ} (digits : Fin l → Fin p) :
    (∏ j, digitWeight (digits j)) = 2 ^ (l - highCount digits) := by
  induction l with
  | zero => simp [highCount]
  | succ l ih =>
    let tail := fun j : Fin l => digits j.succ
    have ht : highCount tail ≤ l := by
      calc
        _ ≤ ∑ _j : Fin l, 1 := Finset.sum_le_sum (fun j _ => by
          split <;> omega)
        _ = l := by simp
    rw [Fin.prod_univ_succ]
    change digitWeight (digits 0) * (∏ j, digitWeight (tail j)) = _
    rw [ih tail]
    unfold highCount
    rw [Fin.sum_univ_succ]
    change digitWeight (digits 0) * 2 ^ (l - highCount tail) =
      2 ^ (l+1 - ((if p ≤ 2 * (digits 0 : ℕ) then 1 else 0) + highCount tail))
    by_cases hh : p ≤ 2 * (digits 0 : ℕ)
    · simp [digitWeight, hh, show l+1-(1+highCount tail)=l-highCount tail by omega]
    · simp only [digitWeight, if_neg hh, zero_add]
      rw [show l+1-highCount tail = l-highCount tail+1 by omega, pow_succ, mul_comm]

theorem total_product_weight (p l : ℕ) :
    (∑ digits : Fin l → Fin p, ∏ j, digitWeight (digits j)) = (∑ d : Fin p, digitWeight d)^l := by
  classical
  induction l with
  | zero => simp
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l + 1) => Fin p)
    calc
      _ = ∑ pair : Fin p × (Fin l → Fin p), ∏ j, digitWeight ((e pair) j) := by
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ d : Fin p, ∑ tail : Fin l → Fin p, digitWeight d * (∏ j, digitWeight (tail j)) := by
        rw [Fintype.sum_prod_type]
        simp [e, Fin.prod_univ_succ, Fin.consEquiv]
      _ = _ := by simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

/-- The set with at most t high digits occupies a bounded fraction of the
complete base-p digit block. The bound is expressed without division. -/
theorem fewHigh_le (p l t : ℕ) :
    2^(l-t) * ((univ : Finset (Fin l → Fin p)).filter
      (fun digits => highCount digits ≤ t)).card ≤ (∑ d : Fin p, digitWeight d)^l := by
  classical
  let good := (univ : Finset (Fin l → Fin p)).filter (fun digits => highCount digits ≤ t)
  calc
    _ = ∑ digits : Fin l → Fin p, if digits ∈ good then 2^(l-t) else 0 := by
      simp [good, Finset.sum_ite, Nat.mul_comm]
    _ ≤ ∑ digits : Fin l → Fin p, ∏ j, digitWeight (digits j) := by
      apply Finset.sum_le_sum
      intro digits _
      split
      next hd =>
        rw [digitWeight_prod]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mem_filter.mp hd).2 l)
      next => exact Nat.zero_le _
    _ = _ := total_product_weight p l

theorem total_digit_weight_le (p : ℕ) (hp : 2 ≤ p) :
    3 * (∑ d : Fin p, digitWeight d) ≤ 5 * p := by
  classical
  let low : Finset (Fin p) := univ.filter fun d => 2 * (d : ℕ) < p
  have hlow : low.card ≤ (p+1)/2 := by
    rw [← card_range ((p+1)/2)]
    apply card_le_card_of_injOn (fun d : Fin p => d.val)
    · intro d hd
      apply mem_range.mpr
      have h := (mem_filter.mp hd).2
      change (d : ℕ) < (p+1)/2
      omega
    · intro a _ b _ hab
      exact Fin.ext hab
  have hsum : (∑ d : Fin p, digitWeight d) = p + low.card := by
    calc
      _ = ∑ d : Fin p, (1 + if d ∈ low then 1 else 0) := by
        apply sum_congr rfl
        intro d _
        by_cases h : p ≤ 2 * (d : ℕ)
        · simp [digitWeight, h, low, not_lt_of_ge h]
        · simp [digitWeight, h, low, lt_of_not_ge h]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  omega

def baseDigits {p : ℕ} (hp : 0 < p) (l n : ℕ) : Fin l → Fin p :=
  fun j => ⟨n / p^(j : ℕ) % p, Nat.mod_lt _ hp⟩

theorem baseDigits_inj {p l m n : ℕ} (hp : 0 < p)
    (hm : m < p^l) (hn : n < p^l) (hd : baseDigits hp l m = baseDigits hp l n) :
    m = n := by
  induction l generalizing m n with
  | zero => simp only [pow_zero] at hm hn; omega
  | succ l ih =>
    have h0 := congrArg Fin.val (congrFun hd 0)
    change m / p^0 % p = n / p^0 % p at h0
    simp only [pow_zero, Nat.div_one] at h0
    have htail : baseDigits hp l (m/p) = baseDigits hp l (n/p) := by
      funext j
      apply Fin.ext
      have hj := congrArg Fin.val (congrFun hd j.succ)
      simpa [baseDigits, Nat.div_div_eq_div_mul, pow_succ'] using hj
    have hh := ih (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hm))
      (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hn)) htail
    exact (Nat.mod_add_div m p).symm.trans (by rw [h0,hh,Nat.mod_add_div])

/-- Exact digit estimate for one complete residue block. -/
theorem fewHigh_residues (p l t : ℕ) (hp : 2 ≤ p) :
    3^l * 2^(l-t) * ((range (p^l)).filter
      (fun n => highCount (baseDigits (by omega : 0 < p) l n) ≤ t)).card ≤ (5*p)^l := by
  classical
  have hp' : 0 < p := by omega
  let D := (range (p^l)).filter (fun n => highCount (baseDigits hp' l n) ≤ t)
  let G := (univ : Finset (Fin l → Fin p)).filter (fun d => highCount d ≤ t)
  have hc : D.card ≤ G.card := by
    apply card_le_card_of_injOn (baseDigits hp' l)
    · intro n hn
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hn).2⟩
    · intro a ha b hb hab
      exact baseDigits_inj hp' (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp hb).1) hab
  calc
    _ = 3^l * (2^(l-t) * D.card) := by rw [Nat.mul_assoc]
    _ ≤ 3^l * (2^(l-t) * G.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ ≤ 3^l * (∑ d : Fin p, digitWeight d)^l :=
      Nat.mul_le_mul_left _ (fewHigh_le p l t)
    _ = (3 * ∑ d : Fin p, digitWeight d)^l := (mul_pow ..).symm
    _ ≤ (5*p)^l := Nat.pow_le_pow_left (total_digit_weight_le p hp) l

theorem baseDigits_mod {p : ℕ} (hp : 0 < p) (l n : ℕ) :
    baseDigits hp l (n % p^l) = baseDigits hp l n := by
  funext j
  apply Fin.ext
  change n % p^l / p^(j : ℕ) % p = n / p^(j : ℕ) % p
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow _ (by have := j.isLt; omega)), pow_succ, Nat.mod_mul_right_div_self]

/-- The digit bound over an interval, including any incomplete last block. -/
theorem fewHigh_range (p l t X : ℕ) (hp : 2 ≤ p) :
    3^l * 2^(l-t) * ((range X).filter
      (fun n => highCount (baseDigits (by omega : 0 < p) l n) ≤ t)).card ≤
      (5*p)^l * (X / p^l + 1) := by
  classical
  have hp' : 0 < p := by omega
  let src := (range X).filter (fun n => highCount (baseDigits hp' l n) ≤ t)
  let residues := (range (p^l)).filter (fun n => highCount (baseDigits hp' l n) ≤ t)
  have hcard : src.card ≤ residues.card * (X / p^l + 1) := by
    rw [← card_range (X / p^l + 1), ← card_product]
    apply card_le_card_of_injOn (fun n : ℕ => (n % p^l, n / p^l))
    · intro n hn
      obtain ⟨hX, ht⟩ := mem_filter.mp hn
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (Nat.pow_pos hp')), ?_⟩, ?_⟩
      · simpa only [baseDigits_mod] using ht
      · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hX).le))
    · intro m _ n _ he
      have hm := congrArg Prod.fst he
      have hn := congrArg Prod.snd he
      change m % p^l = n % p^l at hm
      change m / p^l = n / p^l at hn
      rw [← Nat.mod_add_div m (p^l), hm, hn, Nat.mod_add_div]
  calc
    _ ≤ (3^l * 2^(l-t)) * (residues.card * (X/p^l+1)) := Nat.mul_le_mul_left _ hcard
    _ = (3^l * 2^(l-t) * residues.card) * (X/p^l+1) := by simp only [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (fewHigh_residues p l t hp)


theorem highCount_le_valuation {p : ℕ} (hp : p.Prime) (l n : ℕ) :
    highCount (baseDigits hp.pos l n) ≤ n.centralBinom.factorization p := by
  classical
  have hlog : Nat.log p (2*n) < 2*n+1 := Nat.lt_succ_of_le (Nat.log_le_self p _)
  have hval := Nat.factorization_choose' (n:=n) (k:=n) hp
    (b:=2*n+1) (by simpa [two_mul] using hlog)
  have hval' : n.centralBinom.factorization p =
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
    simpa [Nat.centralBinom, two_mul] using hval
  rw [hval', highCount, ← card_filter]
  apply card_le_card_of_injOn (fun j : Fin l => (j : ℕ) + 1)
  · intro j hj
    have hhigh : p ≤ 2 * (n / p^(j : ℕ) % p) := (mem_filter.mp hj).2
    have hstep : p^((j : ℕ)+1) ≤ 2 * (n % p^((j : ℕ)+1)) := by
      have hd : n % p^((j : ℕ)+1) / p^(j : ℕ) = n / p^(j : ℕ) % p := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      have he := Nat.div_mul_le_self (n % p^((j : ℕ)+1)) (p^(j : ℕ))
      rw [hd] at he
      calc
        _ = p * p^(j : ℕ) := pow_succ' _ _
        _ ≤ (2 * (n / p^(j : ℕ) % p)) * p^(j : ℕ) := Nat.mul_le_mul_right _ hhigh
        _ = 2 * ((n / p^(j : ℕ) % p) * p^(j : ℕ)) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (n % p^((j : ℕ)+1)) := Nat.mul_le_mul_left _ he
    have hsize := hstep.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have hjp := (Nat.lt_two_pow_self : (j : ℕ)+1 < 2^((j : ℕ)+1)).le.trans
      (Nat.pow_le_pow_left hp.two_le _)
    change (j : ℕ)+1 ∈ (Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hstep⟩
  · intro a _ b _ hh
    change (a : ℕ)+1 = (b : ℕ)+1 at hh
    exact Fin.ext (by omega)

/-- A uniform bound for the endpoints whose central binomial coefficient has
few factors of a given prime. -/
theorem fewValuations_range {p : ℕ} (hp : p.Prime) (l t X : ℕ) :
    3^l * 2^(l-t) * ((range X).filter
      (fun n => n.centralBinom.factorization p ≤ t)).card ≤
      (5*p)^l * (X / p^l + 1) := by
  classical
  apply le_trans _ (fewHigh_range p l t X hp.two_le)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨hX,ht⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hX,(highCount_le_valuation hp l n).trans ht⟩


/-- Choose four digits per unit of the exponential saving. -/
theorem fewValuations_decay {p : ℕ} (hp : p.Prime) (m t X : ℕ)
    (ht : t ≤ m) (hX : p^(4*m) ≤ X) :
    2^(m-t) * ((range X).filter
      (fun n => n.centralBinom.factorization p ≤ t)).card ≤ 2*X := by
  classical
  let l := 4*m
  let f := (range X).filter (fun n => n.centralBinom.factorization p ≤ t)
  let A : ℕ := 3^l * 2^(l-t)
  have htl : t ≤ l := by dsimp [l]; omega
  have hA : 0 < A := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hsample : p^l * (X/p^l+1) ≤ 2*X := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p^l) (X/p^l), two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hX
  have h5 : 2^m * 5^l ≤ (3:ℕ)^l * 2^l := by
    have h := Nat.pow_le_pow_left (by decide : 2*5^4 ≤ (3:ℕ)^4 * 2^4) m
    simpa only [l, mul_pow, ← pow_mul] using h
  have hA' : 3^l * 2^l = A * 2^t := by
    dsimp [A]
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel htl]
  have hb : A * (2^m * f.card) ≤ A * (2^t * (2*X)) := by
    calc
      _ = 2^m * (A * f.card) := by ac_rfl
      _ ≤ 2^m * ((5*p)^l * (X/p^l+1)) :=
        Nat.mul_le_mul_left _ (fewValuations_range hp l t X)
      _ = (2^m * 5^l) * (p^l * (X/p^l+1)) := by simp only [mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (3^l * 2^l) * (2*X) := Nat.mul_le_mul h5 hsample
      _ = _ := by rw [hA', Nat.mul_assoc]
  have hb' := Nat.le_of_mul_le_mul_left hb hA
  rw [show (2:ℕ)^m = 2^t * 2^(m-t) by rw [← pow_add, Nat.add_sub_of_le ht],
    Nat.mul_assoc] at hb'
  exact Nat.le_of_mul_le_mul_left hb' (Nat.pow_pos (by decide))

end Erdos396DigitWeights
