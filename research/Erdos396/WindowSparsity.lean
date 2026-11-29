import Mathlib.Tactic.Linarith
import DigitWeights
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Erdos396WindowSparsity

open Finset Erdos396DigitWeights

private theorem valuation_le_difference {p m n : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hn : n ≠ 0) (h : m < n) :
    min (m.factorization p) (n.factorization p) ≤ (n-m).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt h)).mp
  exact Nat.dvd_sub ((hp.pow_dvd_iff_le_factorization hn).mpr (min_le_right ..))
    ((hp.pow_dvd_iff_le_factorization hm).mpr (min_le_left ..))

private theorem factorial_valuation_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p ≤ n :=
  (Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self n _)

/-- A maximal factor admits at most the factorial valuations of the distances
on its two sides as additional demand. -/
theorem window_demand_bound {p w n : ℕ} (hp : p.Prime) (hw : 0 < w) (hn : w ≤ n) :
    ∃ i < w, (n.descFactorial w).factorization p ≤ (n-i).factorization p + (w-1) := by
  let f := fun j : ℕ => (n-j).factorization p
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range w) f
    ⟨0, mem_range.mpr hw⟩
  have hi' := mem_range.mp hi
  let right := w-(i+1)
  have hsplit : w = (i+1)+right := by dsimp [right]; omega
  have hnsub (j : ℕ) (hj : j < w) : n-j ≠ 0 := Nat.sub_ne_zero_of_lt (hj.trans_le hn)
  have hl : (∑ j ∈ range i, f j) ≤ i.factorial.factorization p := by
    calc
      _ ≤ ∑ j ∈ range i, (i-j).factorization p := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hm := hmax j (mem_range.mpr (hj'.trans hi'))
        have hdiff := valuation_le_difference hp (hnsub i hi') (hnsub j (hj'.trans hi'))
          (show n-i < n-j by omega)
        change (n-j).factorization p ≤ (n-i).factorization p at hm
        rw [min_eq_right hm, show n-j-(n-i)=i-j by omega] at hdiff
        exact hdiff
      _ = _ := by
        rw [← Nat.factorization_prod_apply (fun j hj =>
          Nat.sub_ne_zero_of_lt (mem_range.mp hj)), ← Nat.descFactorial_eq_prod_range,
          Nat.descFactorial_self]
  have hr : (∑ j ∈ range right, f (i+1+j)) ≤ right.factorial.factorization p := by
    calc
      _ ≤ ∑ j ∈ range right, (j+1).factorization p := by
        apply sum_le_sum
        intro j hj
        have hj' : i+1+j < w := by have := mem_range.mp hj; omega
        have hm := hmax (i+1+j) (mem_range.mpr hj')
        have hdiff := valuation_le_difference hp (hnsub _ hj') (hnsub i hi')
          (show n-(i+1+j) < n-i by omega)
        change (n-(i+1+j)).factorization p ≤ (n-i).factorization p at hm
        rw [min_eq_left hm, show n-i-(n-(i+1+j))=j+1 by omega] at hdiff
        exact hdiff
      _ = _ := by rw [← Nat.factorization_prod_apply (fun j _ => Nat.succ_ne_zero j),
        Finset.prod_range_add_one_eq_factorial]
  have hs : (n.descFactorial w).factorization p =
      (∑ j ∈ range i, f j) + f i + ∑ j ∈ range right, f (i+1+j) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply
      (fun j hj => hnsub j (mem_range.mp hj))]
    change (∑ j ∈ range w, f j) = _
    conv_lhs => rw [hsplit, sum_range_add, sum_range_succ]
  refine ⟨i, hi', ?_⟩
  have hleft := hl.trans (factorial_valuation_le hp i)
  have hright := hr.trans (factorial_valuation_le hp right)
  change (n.descFactorial w).factorization p ≤ f i + (w-1)
  omega


private theorem valuation_of_large_prime {p w n : ℕ} (hp : p.Prime) (hw : w < p)
    (hn : w ≤ n) (hv : 2 ≤ (n.descFactorial w).factorization p) :
    ∃ i < w, p^2 ∣ n-i := by
  have hn' (j : ℕ) (hj : j ∈ range w) : n-j ≠ 0 :=
    Nat.sub_ne_zero_of_lt ((mem_range.mp hj).trans_le hn)
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hn'] at hv
  have hex : ∃ j ∈ range w, p ∣ n-j := by
    by_contra! h
    have hz : (∑ j ∈ range w, (n-j).factorization p) = 0 := by
      apply sum_eq_zero
      exact fun j hj => Nat.factorization_eq_zero_of_not_dvd (h j hj)
    omega
  obtain ⟨i, hi, hiD⟩ := hex
  have hu (j : ℕ) (hj : j ∈ range w) (hne : j ≠ i) : ¬ p ∣ n-j := by
    intro hd
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne hne with hj0 | hj0
    · have hdiff : p ∣ i-j := by
        simpa only [show n-j-(n-i)=i-j by omega] using Nat.dvd_sub hd hiD
      have hf := Nat.le_of_dvd (Nat.sub_pos_of_lt hj0) hdiff
      omega
    · have hdiff : p ∣ j-i := by
        simpa only [show n-i-(n-j)=j-i by omega] using Nat.dvd_sub hiD hd
      have hf := Nat.le_of_dvd (Nat.sub_pos_of_lt hj0) hdiff
      omega
  rw [sum_eq_single i (fun j hj hne => Nat.factorization_eq_zero_of_not_dvd (hu j hj hne))
    (by simp [hi])] at hv
  exact ⟨i, mem_range.mp hi, (hp.pow_dvd_iff_le_factorization (hn' i hi)).mpr hv⟩

private def shiftedMultiples (X i q : ℕ) : Finset ℕ :=
  (range (X/q)).image fun j => i + q*(j+1)

private theorem shiftedMultiples_card (X i q : ℕ) :
    (shiftedMultiples X i q).card ≤ X/q := by
  exact card_image_le.trans (by simp)

private theorem mem_shiftedMultiples {X i q n : ℕ} (hX : n < X) (hi : i < n)
    (hd : q ∣ n-i) : n ∈ shiftedMultiples X i q := by
  obtain ⟨k,hk⟩ := hd
  have hprod : 0 < q*k := by omega
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hprod)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hprod)
  have hle : k ≤ X/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; omega)
  apply mem_image.mpr
  refine ⟨k-1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hk0]
  omega

/-- The telescoping square count adapts @physbuzz's moving-cutoff reduction. -/
private theorem square_step (X j : ℕ) (hj : 0 < j) :
    X/(j+1) + X/(j+1)^2 ≤ X/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h := Nat.div_mul_le_self (X/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self X (j+1)
  nlinarith only [h,h',Nat.zero_le (X/(j+1)^2)]

private theorem square_telescope (X P l : ℕ) (hP : 0 < P) :
    (∑ j ∈ range l, X/(P+j+1)^2) + X/(P+l) ≤ X/P := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have hs := square_step X (P+l) (by omega)
    rw [show P+(l+1)=P+l+1 by omega]
    omega

private def aboveSquares (X w P : ℕ) : Finset ℕ :=
  (range w).biUnion fun i =>
    (range X).biUnion fun j => shiftedMultiples X i ((P+j+1)^2)

private theorem aboveSquares_card (X w P : ℕ) (hP : 0 < P) :
    (aboveSquares X w P).card ≤ w*(X/P) := by
  unfold aboveSquares
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range w, X/P := by
      apply sum_le_sum
      intro i _
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => shiftedMultiples_card X i ((P+j+1)^2))).trans
      exact (Nat.le_add_right ..).trans (square_telescope X P X hP)
    _ = _ := by simp

private theorem mem_aboveSquares {X w P n i p : ℕ}
    (hn : n<X) (hw : w≤n) (hi : i<w) (hp : P<p)
    (hd : p^2 ∣ n-i) : n ∈ aboveSquares X w P := by
  have hp' := Nat.le_of_dvd (Nat.sub_pos_of_lt (hi.trans_le hw))
    (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd)
  let j := p-(P+1)
  have hj : P+j+1=p := by dsimp [j]; omega
  have hjX : j<X := by dsimp [j]; omega
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr hjX,?_⟩⟩
  rw [hj]
  exact mem_shiftedMultiples hn (hi.trans_le hw) hd


private def highPowers (X w P a : ℕ) : Finset ℕ :=
  (range w).biUnion fun i =>
    (Icc 2 P).biUnion fun p => shiftedMultiples X i (p^a)

private theorem highPowers_card (X w P a : ℕ) :
    2^a * (highPowers X w P a).card ≤ w*P*X := by
  have hcut : (Icc 2 P).card ≤ P := by simp [Nat.card_Icc]
  have hc (i : ℕ) :
      2^a * ((Icc 2 P).biUnion fun p => shiftedMultiples X i (p^a)).card ≤ P*X := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ Icc 2 P, X := by
        apply sum_le_sum
        intro p hp
        have hd : 2^a ≤ p^a := Nat.pow_le_pow_left (mem_Icc.mp hp).1 _
        have h : X/p^a ≤ X/2^a := Nat.div_le_div_left hd (Nat.pow_pos (by decide))
        exact (Nat.mul_le_mul_left _ ((shiftedMultiples_card ..).trans h)).trans
          (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
      _ = (Icc 2 P).card*X := by simp
      _ ≤ P*X := Nat.mul_le_mul_right _ hcut
  unfold highPowers
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum, Nat.mul_assoc]
  exact (sum_le_sum (fun i _ => hc i)).trans_eq (by simp)

private def lowValuations (X P t : ℕ) : Finset ℕ := by
  classical
  exact ((Icc 2 P).filter Nat.Prime).biUnion fun p =>
    (range X).filter (fun n => n.centralBinom.factorization p ≤ t)

private theorem lowValuations_card (X P t s : ℕ) (ht : t≤s) (hX : P^(4*s) ≤ X) :
    2^(s-t) * (lowValuations X P t).card ≤ P*(2*X) := by
  classical
  unfold lowValuations
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _p ∈ (Icc 2 P).filter Nat.Prime, 2*X := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hP,hprime⟩ := mem_filter.mp hp
      exact fewValuations_decay hprime s t X ht
        ((Nat.pow_le_pow_left (mem_Icc.mp hP).2 _).trans hX)
    _ = ((Icc 2 P).filter Nat.Prime).card*(2*X) := by simp
    _ ≤ P*(2*X) := Nat.mul_le_mul_right _ (card_filter_le .. |>.trans (by simp [Nat.card_Icc]))

/-- Any endpoint not in the covering set needs only the test for simple
prime divisors above the cutoff. -/
theorem deficient_windows (w r lam X : ℕ) (hw : 0 < w) (hlam : w ≤ 2^lam)
    (hX : (2^(r+lam+2))^(4*(4*r+3*lam+w+10)) ≤ X) :
    ∃ bad : Finset ℕ, 2^(r+3)*bad.card ≤ 5*X ∧
      ∀ n < X, w ≤ n → ∀ p : ℕ, p.Prime →
      n.centralBinom.factorization p < (n.descFactorial w).factorization p →
      (p ≤ 2^(r+lam+2) ∨ 2 ≤ (n.descFactorial w).factorization p) → n ∈ bad := by
  classical
  let P : ℕ := 2^(r+lam+2)
  let a := 2*r+2*lam+5
  let s := 4*r+3*lam+w+10
  let t := a+w
  let scale : ℕ := 2^(r+3)
  let A := aboveSquares X w P
  let B := highPowers X w P a
  let C := lowValuations X P t
  have hp0 : 0 < P := Nat.pow_pos (by decide)
  have hwp : w < P := hlam.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hscale : scale*2^lam = 2*P := by
    dsimp [scale,P]
    rw [← pow_add, ← pow_succ', show r+3+lam = r+lam+2+1 by omega]
  have ha : scale*(2^lam*P) = 2^a := by
    dsimp [a,scale,P]
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hs : 2^(s-t) = P*scale := by
    dsimp [s,t,a,scale,P]
    rw [← pow_add]
    congr 1
    omega
  have hA : scale*A.card ≤ 2*X := by
    calc
      _ ≤ scale*(w*(X/P)) := Nat.mul_le_mul_left _ (aboveSquares_card X w P hp0)
      _ ≤ (scale*2^lam)*(X/P) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlam)
      _ ≤ _ := by
        rw [hscale, Nat.mul_assoc, Nat.mul_comm P]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hB : scale*B.card ≤ X := by
    have h : (2^lam*P)*(scale*B.card) ≤ (2^lam*P)*X := by
      calc
        _ = (scale*(2^lam*P))*B.card := by ac_rfl
        _ = 2^a*B.card := by rw [ha]
        _ ≤ w*P*X := highPowers_card X w P a
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlam)
    exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (Nat.pow_pos (by decide : 0<(2:ℕ))) hp0)
  have hC : scale*C.card ≤ 2*X := by
    have h := lowValuations_card X P t s (by dsimp [t,a,s]; omega) hX
    rw [hs, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h hp0
  refine ⟨A ∪ B ∪ C, ?_, ?_⟩
  · calc
      scale*(A ∪ B ∪ C).card ≤ scale*((A ∪ B).card+C.card) :=
        Nat.mul_le_mul_left _ (card_union_le (A ∪ B) C)
      _ ≤ scale*(A.card+B.card+C.card) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_union_le A B) _)
      _ ≤ 5*X := by rw [Nat.mul_add, Nat.mul_add]; omega
  · intro n hn hwN p hp hdeficient hcases
    by_cases hsmall : p≤P
    · by_cases hbig : ∃ i < w, p^a ∣ n-i
      · obtain ⟨i,hi,hd⟩ := hbig
        apply mem_union_left _ (mem_union_right _ ?_)
        exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,
          mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hp.two_le,hsmall⟩,
            mem_shiftedMultiples hn (hi.trans_le hwN) hd⟩⟩
      · obtain ⟨i,hi,hbound⟩ := window_demand_bound hp hw hwN
        have hv : (n-i).factorization p < a := by
          by_contra! hh
          exact hbig ⟨i,hi,(hp.pow_dvd_iff_le_factorization
            (Nat.sub_ne_zero_of_lt (hi.trans_le hwN))).mpr hh⟩
        apply mem_union_right _
        exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hsmall⟩,hp⟩,
          mem_filter.mpr ⟨mem_range.mpr hn, by dsimp [t]; omega⟩⟩
    · have hv := hcases.resolve_left hsmall
      have hpP : P<p := by omega
      obtain ⟨i,hi,hd⟩ := valuation_of_large_prime hp (hwp.trans hpP) hwN hv
      exact mem_union_left _ (mem_union_left _ (mem_aboveSquares hn hwN hi hpP hd))

end Erdos396WindowSparsity
