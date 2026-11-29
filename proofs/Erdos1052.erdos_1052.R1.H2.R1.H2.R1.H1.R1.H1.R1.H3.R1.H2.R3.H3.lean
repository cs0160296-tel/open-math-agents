import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

-- Scale the product directly to compare the two rational thresholds.

open scoped BigOperators

private lemma scaledProduct (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 ≤ ∏ i ∈ s, (1 + f i) ∧
    1 + (24 / 5 : ℚ) * ((∏ i ∈ s, (1 + f i)) - 1) ≤ ∏ i ∈ s, (1 + (24 / 5 : ℚ) * f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hp, hs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hx := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨by nlinarith [mul_nonneg hx (sub_nonneg.mpr hp)], ?_⟩
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 + (24 / 5 : ℚ) * f a by linarith)
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hp)]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H3 := by
  intro S hz hprod hbig
  by_contra! hc
  have hk : (21 : ℚ) ≤ S.card := by exact_mod_cast (show 21 ≤ S.card by omega)
  have hpos z (h : z ∈ S) : (0 : ℚ) < z := by
    exact_mod_cast (show 0 < z by have := hz z h; omega)
  have hb := (scaledProduct S (fun z => 5 / (z : ℚ))
    (fun z h => div_nonneg (by norm_num) (hpos z h).le)).2
  have hcompare : (∏ z ∈ S, (1 + (24 / 5 : ℚ) * (5 / (z : ℚ)))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod
    · intro z h
      linarith [div_nonneg (by norm_num : (0 : ℚ) ≤ 5) (hpos z h).le]
    · intro z h
      have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz z h
      let d := (z : ℚ) - 2 - S.card
      have hd : 0 < d := by dsimp [d]; linarith
      have hd' : d ≤ (z : ℚ) := by dsimp [d]; linarith
      have hh : (24 : ℚ) / z ≤ ((S.card : ℚ) + 3) / d :=
        (div_le_div_iff₀ (hpos z h) hd).2 (by
          nlinarith [mul_nonneg (sub_nonneg.mpr hk) (hpos z h).le])
      change 1 + (24 / 5 : ℚ) * (5 / (z : ℚ)) ≤ ((z : ℚ) + 1) / d
      calc
        _ = 1 + (24 : ℚ) / z := by ring
        _ ≤ 1 + ((S.card : ℚ) + 3) / d := by linarith only [hh]
        _ = d / d + ((S.card : ℚ) + 3) / d := by rw [div_self hd.ne']
        _ = _ := by rw [← add_div]; dsimp [d]; congr 1; ring
  linarith [hb.trans (hcompare.trans hprod)]
