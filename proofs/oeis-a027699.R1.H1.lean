import OMAReductions.R_oeis_a027699_R1

namespace OMA.OdiousAmbient

open OMA.S_oeis_a027699

def sign (n : ℕ) : ℤ := if s2 n % 2 = 0 then 1 else -1

def weight (n : ℕ) : ℤ := if n % 3 = 1 then 0 else sign n

def ambient (n : ℕ) : ℤ :=
  if n % 6 = 1 ∨ n % 6 = 5 then (if s2 n % 2 = 1 then 1 else -1) else 0

def runningSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => runningSum f n + f n

lemma prefix_eq_sum (f : ℕ → ℤ) (n : ℕ) : runningSum f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [runningSum]
  | succ n ih => rw [runningSum, Finset.sum_range_succ, ih]

lemma digitSum_even (n : ℕ) : s2 (2 * n) = s2 n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold s2
    rw [show 2 * (n + 1) = 0 + 2 * (n + 1) by omega,
      Nat.digits_add 2 (by decide) 0 (n + 1) (by decide) (by omega)]
    simp

lemma digitSum_odd (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 := by
  unfold s2
  rw [show 2 * n + 1 = 1 + 2 * n by omega,
    Nat.digits_add 2 (by decide) 1 n (by decide) (by omega)]
  simp [Nat.add_comm]

lemma sign_even (n : ℕ) : sign (2 * n) = sign n := by simp [sign, digitSum_even]

lemma sign_odd (n : ℕ) : sign (2 * n + 1) = -sign n := by
  unfold sign
  rw [digitSum_odd]
  by_cases h : s2 n % 2 = 0
  · have hh : (s2 n + 1) % 2 ≠ 0 := by omega
    simp [h, hh]
  · have hh : (s2 n + 1) % 2 = 0 := by omega
    simp [h, hh]

lemma sign_upper (n : ℕ) : sign n ≤ 1 := by unfold sign; split <;> omega

lemma weight_lower (n : ℕ) : -1 ≤ weight n := by
  unfold weight sign
  split
  · omega
  · split <;> omega

lemma total_even (n : ℕ) : runningSum sign (2 * n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, runningSum, runningSum, ih, sign_even, sign_odd]
    omega

lemma total_upper (n : ℕ) : runningSum sign n ≤ 1 := by
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [hk, total_even]; omega
  · rw [hk, runningSum, total_even, zero_add]; exact sign_upper _

lemma block (k : ℕ) :
    weight (4 * k) + weight (4 * k + 1) + weight (4 * k + 2) + weight (4 * k + 3) =
      3 * weight k - 2 * sign k := by
  have h0 : sign (4 * k) = sign k := by
    rw [show 4 * k = 2 * (2 * k) by omega, sign_even, sign_even]
  have h1 : sign (4 * k + 1) = -sign k := by
    rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, sign_odd, sign_even]
  have h2 : sign (4 * k + 2) = -sign k := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, sign_even, sign_odd]
  have h3 : sign (4 * k + 3) = sign k := by
    rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, sign_odd, sign_odd, neg_neg]
  have r0 : ((4 * k) % 3 = 1) ↔ k % 3 = 1 := by omega
  have r1 : ((4 * k + 1) % 3 = 1) ↔ k % 3 = 0 := by omega
  have r2 : ((4 * k + 2) % 3 = 1) ↔ k % 3 = 2 := by omega
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hk | hk | hk <;>
    simp [weight, r0, r1, r2, hk, h0, h1, h2, h3] <;> omega

lemma prefix_block (k : ℕ) : runningSum weight (4 * k) = 3 * runningSum weight k - 2 * runningSum sign k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 by omega]
    rw [runningSum, runningSum, runningSum, runningSum, ih, runningSum, runningSum]
    have h := block k
    omega

lemma prefix_tail (k d : ℕ) : runningSum weight k - d ≤ runningSum weight (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    change runningSum weight k - ((d + 1 : ℕ) : ℤ) ≤ runningSum weight (k + d) + weight (k + d)
    have h := weight_lower (k + d)
    omega

lemma prefix_positive (k : ℕ) (hk : 16 ≤ k) : 3 ≤ runningSum weight k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 64
    · have hbase : ∀ i : Fin 48, 3 ≤ runningSum weight (16 + i.val) := by decide +kernel
      have h := hbase ⟨k - 16, by omega⟩
      simpa [show 16 + (k - 16) = k by omega] using h
    · have hq : 3 ≤ runningSum weight (k / 4) := ih (k / 4) (by omega) (by omega)
      have ht := total_upper (k / 4)
      have hl := prefix_tail (4 * (k / 4)) (k % 4)
      rw [prefix_block, show 4 * (k / 4) + k % 4 = k by omega] at hl
      omega

lemma ambient_even (k : ℕ) : ambient (2 * k) = 0 := by
  have h : ¬ ((2 * k) % 6 = 1 ∨ (2 * k) % 6 = 5) := by omega
  simp [ambient, h]

lemma ambient_odd (k : ℕ) : ambient (2 * k + 1) = weight k := by
  have h : ((2 * k + 1) % 6 = 1 ∨ (2 * k + 1) % 6 = 5) ↔ k % 3 ≠ 1 := by omega
  unfold ambient weight sign
  simp only [h, digitSum_odd]
  by_cases hk : k % 3 = 1
  · simp [hk]
  · have hs : (s2 k + 1) % 2 = 1 ↔ s2 k % 2 = 0 := by omega
    simp [hk, hs]

lemma ambient_pair (k : ℕ) : runningSum ambient (2 * k) = runningSum weight k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, runningSum, runningSum, ih,
      ambient_even, ambient_odd, add_zero, runningSum]

lemma ambient_nonnegative (m : ℕ) (hm : 32 ≤ m) : 0 ≤ runningSum ambient (m + 1) := by
  have hp := prefix_positive ((m + 1) / 2) (by omega)
  have h : m + 1 = 2 * ((m + 1) / 2) ∨ m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
  rcases h with he | ho
  · conv_rhs => rw [he, ambient_pair]
    omega
  · conv_rhs => rw [ho, runningSum, ambient_pair, ambient_even, add_zero]
    omega

end OMA.OdiousAmbient

theorem OMA.solution : OMA.R_oeis_a027699_R1.H1 := by
  intro m hm
  have h := OMA.OdiousAmbient.ambient_nonnegative m hm
  rw [OMA.OdiousAmbient.prefix_eq_sum] at h
  simpa only [OMA.OdiousAmbient.ambient, Finset.sum_filter] using h
