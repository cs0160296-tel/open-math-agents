import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing long-cycle decompositions to endpoint lengths and balancing

At a fixed cycle count there is one starting multiset. Its lengths are at the endpoints
of the admissible interval, with at most one in between. To reach an arbitrary admissible
list, transfer one unit from a longer length to a shorter length until the prescribed
list is obtained. The proof reverses the moves and uses a decreasing natural measure.
-/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1_H2_R2

open SimpleGraph AlspachConjecture

/- Lengths in `[lo, hi]` with prescribed sum and at least one length below `hi`. -/
set_option quotPrecheck false in
local notation "Admissible" =>
  (fun (lo hi total : ℕ) (m : Multiset ℕ) =>
    (∀ x ∈ m, lo ≤ x ∧ x ≤ hi) ∧ (∃ x ∈ m, x < hi) ∧ m.sum = total)

/- At most one length lies strictly between the endpoints, counted with multiplicity. -/
set_option quotPrecheck false in
local notation "AtEndpoints" =>
  (fun (lo hi : ℕ) (m : Multiset ℕ) => (m.filter fun x => lo < x ∧ x < hi).card ≤ 1)

set_option quotPrecheck false in
local notation "weight" =>
  (fun (hi : ℕ) (m : Multiset ℕ) => (m.map fun x => hi * hi - x * x).sum)

private theorem weight_step {lo hi a b : ℕ} (m : Multiset ℕ)
    (ha : lo < a) (hab : a ≤ b) (hb : b < hi) :
    weight hi ((a - 1) ::ₘ (b + 1) ::ₘ m) < weight hi (a ::ₘ b ::ₘ m) := by
  have ha1 : a - 1 + 1 = a := by omega
  have hsq : a * a + b * b < (a - 1) * (a - 1) + (b + 1) * (b + 1) := by
    nlinarith only [ha1, hab]
  have bound (x : ℕ) (hx : x ≤ hi) : x * x ≤ hi * hi := Nat.mul_le_mul hx hx
  have h₁ := bound a (by omega)
  have h₂ := bound b (by omega)
  have h₃ := bound (a - 1) (by omega)
  have h₄ := bound (b + 1) (by omega)
  simp only [Multiset.map_cons, Multiset.sum_cons]
  omega

private theorem admissible_step {lo hi total a b : ℕ} (m : Multiset ℕ)
    (ha : lo < a) (hab : a ≤ b) (hb : b < hi)
    (h : Admissible lo hi total (a ::ₘ b ::ₘ m)) :
    Admissible lo hi total ((a - 1) ::ₘ (b + 1) ::ₘ m) := by
  refine ⟨?_, ⟨a - 1, by simp, by omega⟩, ?_⟩
  · intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact h.1 x (by simp [hx])
  · have hs := h.2.2
    simp only [Multiset.sum_cons] at hs ⊢
    omega

private theorem two_interior {lo hi : ℕ} {m : Multiset ℕ} (h : ¬ AtEndpoints lo hi m) :
    ∃ a b r, m = a ::ₘ b ::ₘ r ∧ lo < a ∧ a ≤ b ∧ b < hi := by
  by_contra! hn
  change ¬ (m.filter fun x => lo < x ∧ x < hi).card ≤ 1 at h
  have hpos : 0 < (m.filter fun x => lo < x ∧ x < hi).card := by omega
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨ham, hal, hah⟩ := Multiset.mem_filter.mp ha
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ham
  rw [Multiset.filter_cons_of_pos r (show lo < a ∧ a < hi from ⟨hal, hah⟩),
    Multiset.card_cons] at h
  have hrpos : 0 < (r.filter fun x => lo < x ∧ x < hi).card := by omega
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hrpos
  obtain ⟨hbr, hbl, hbh⟩ := Multiset.mem_filter.mp hb
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hbr
  by_cases hab : a ≤ b
  · exact (not_lt_of_ge (hn a b t rfl hal hab)) hbh
  · exact (not_lt_of_ge (hn b a t (Multiset.cons_swap _ _ _) hbl (by omega))) hah

/- A predicate on admissible length multisets follows from endpoint cases and
one-step balancing. The required balancing moves stay inside the interval. -/
private theorem of_endpoints_and_balance {lo hi total : ℕ} (P : Multiset ℕ → Prop)
    (endpoint : ∀ m, Admissible lo hi total m → AtEndpoints lo hi m → P m)
    (balance : ∀ a b r, lo < a → a ≤ b → b < hi →
      Admissible lo hi total (a ::ₘ b ::ₘ r) →
      P ((a - 1) ::ₘ (b + 1) ::ₘ r) → P (a ::ₘ b ::ₘ r))
    (m : Multiset ℕ) (hm : Admissible lo hi total m) : P m := by
  induction m using (measure (weight hi)).wf.induction with
  | h m ih =>
    by_cases he : AtEndpoints lo hi m
    · exact endpoint m hm he
    · obtain ⟨a, b, r, rfl, ha, hab, hb⟩ := two_interior he
      apply balance a b r ha hab hb hm
      exact ih _ (weight_step r ha hab hb) (admissible_step r ha hab hb hm)

/- The endpoint multiset, obtained by placing the excess over `lo * count` in
as many `hi` entries as possible and then in one residual entry. -/
set_option quotPrecheck false in
local notation "endpointLengths" =>
  (fun (lo hi count total : ℕ) =>
    let excess := total - lo * count
    let width := hi - lo
    let highs := excess / width
    let residue := excess % width
    Multiset.replicate (count - highs - if residue = 0 then 0 else 1) lo +
      Multiset.replicate highs hi +
      (if residue = 0 then 0 else ({lo + residue} : Multiset ℕ)))

private theorem split_lengths {lo hi : ℕ} {m : Multiset ℕ}
    (hlohi : lo < hi) (h : ∀ x ∈ m, lo ≤ x ∧ x ≤ hi) :
    m = Multiset.replicate (m.count lo) lo + Multiset.replicate (m.count hi) hi +
      (m.filter fun x => lo < x ∧ x < hi) := by
  have hhigh :
      (m.filter fun x => x ≠ lo).filter (fun x => x = hi) = m.filter (fun x => x = hi) := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro x hx
    omega
  have hmid :
      (m.filter fun x => x ≠ lo).filter (fun x => x ≠ hi) =
        m.filter (fun x => lo < x ∧ x < hi) := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro x hx
    obtain ⟨_, _⟩ := h x hx
    omega
  calc
    m = m.filter (fun x => x = lo) + m.filter (fun x => x ≠ lo) :=
      (Multiset.filter_add_not _ m).symm
    _ = m.filter (fun x => x = lo) +
          ((m.filter fun x => x ≠ lo).filter (fun x => x = hi) +
          (m.filter fun x => x ≠ lo).filter (fun x => x ≠ hi)) := by
      exact congrArg (fun rest => m.filter (fun x => x = lo) + rest)
        (Multiset.filter_add_not (fun x => x = hi) (m.filter fun x => x ≠ lo)).symm
    _ = _ := by rw [hhigh, hmid, Multiset.filter_eq', Multiset.filter_eq', add_assoc]

private theorem endpointLengths_of_parts {lo hi p q r : ℕ} (hlohi : lo < hi)
    (hr : r < hi - lo) :
    endpointLengths lo hi (p + q + if r = 0 then 0 else 1)
        (lo * (p + q + if r = 0 then 0 else 1) + (r + (hi - lo) * q)) =
      Multiset.replicate p lo + Multiset.replicate q hi +
        (if r = 0 then 0 else {lo + r}) := by
  dsimp only
  rw [Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ (Nat.sub_pos_of_lt hlohi), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]
  by_cases hzero : r = 0
  · simp [hzero]
  · simp [hzero, show p + q + 1 - q - 1 = p by omega]

/- Cardinality and total length uniquely determine an endpoint multiset. -/
private theorem eq_endpointLengths {lo hi : ℕ} {m : Multiset ℕ}
    (hlohi : lo < hi) (h : ∀ x ∈ m, lo ≤ x ∧ x ≤ hi) (hm : AtEndpoints lo hi m) :
    m = endpointLengths lo hi m.card m.sum := by
  let p := m.count lo
  let q := m.count hi
  let mid := m.filter (fun x => lo < x ∧ x < hi)
  have hform : m = Multiset.replicate p lo + Multiset.replicate q hi + mid :=
    split_lengths hlohi h
  have hcard : m.card = p + q + mid.card := by
    simpa only [Multiset.card_add, Multiset.card_replicate] using congrArg Multiset.card hform
  have hsum : m.sum = p * lo + q * hi + mid.sum := by
    simpa [nsmul_eq_mul] using
      congrArg Multiset.sum hform
  have hq : q * hi = q * lo + q * (hi - lo) := by
    rw [← Nat.mul_add, show lo + (hi - lo) = hi by omega]
  have hcases : mid.card = 0 ∨ mid.card = 1 := by
    change mid.card ≤ 1 at hm
    omega
  rcases hcases with h0 | h1
  · have hmid : mid = 0 := Multiset.card_eq_zero.mp h0
    have htotal : m.sum = lo * (p + q + 0) + (0 + (hi - lo) * q) := by
      rw [hsum, hmid, Multiset.sum_zero, hq]
      ring
    refine hform.trans ?_
    rw [hcard, h0, htotal]
    have hr := endpointLengths_of_parts (p := p) (q := q) hlohi
      (r := 0) (by omega)
    simpa [hmid] using hr.symm
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
    have ha' : a ∈ mid := by simp [ha]
    obtain ⟨_, hal, hah⟩ := Multiset.mem_filter.mp ha'
    have hae : a = lo + (a - lo) := by omega
    have hres : a - lo ≠ 0 := by omega
    have htotal : m.sum = lo * (p + q + 1) + ((a - lo) + (hi - lo) * q) := by
      rw [hsum, ha, Multiset.sum_singleton, hq]
      conv_lhs => rw [hae]
      ring
    refine hform.trans ?_
    rw [hcard, h1, htotal]
    have hr := endpointLengths_of_parts (p := p) (q := q) hlohi
      (r := a - lo) (by omega)
    simp only [if_neg hres] at hr
    simpa only [ha, ← hae] using hr.symm

/- The complete graph of order `n` decomposes into cycles of the given lengths. -/
set_option quotPrecheck false in
local notation "Realizable" =>
  (fun (n : ℕ) (m : Multiset ℕ) =>
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m)

private theorem card_mul_bounds {lo hi total : ℕ} {m : Multiset ℕ}
    (hm : Admissible lo hi total m) : lo * m.card ≤ total ∧ total < hi * m.card := by
  have bounds (r : Multiset ℕ) (hr : ∀ x ∈ r, lo ≤ x ∧ x ≤ hi) :
      lo * r.card ≤ r.sum ∧ r.sum ≤ hi * r.card := by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons a r ih =>
      have ha := hr a (Multiset.mem_cons_self _ _)
      have hh := ih fun x hx => hr x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ, Nat.mul_succ]
      omega
  refine ⟨hm.2.2 ▸ (bounds m hm.1).1, ?_⟩
  obtain ⟨x, hx, hlt⟩ := hm.2.1
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hs := hm.2.2
  have hb := (bounds r fun a ha => hm.1 a (Multiset.mem_cons_of_mem ha)).2
  simp only [Multiset.sum_cons] at hs
  rw [Multiset.card_cons, Nat.mul_succ]
  omega

/-- Decompose the complete graph for the canonical starting multiset at each feasible count. -/
def H1 : Prop :=
  ∀ n, Odd n → 5 ≤ n → ∀ count,
    ((n + 5) / 2) * count ≤ n.choose 2 → n.choose 2 < n * count →
    Realizable n (endpointLengths ((n + 5) / 2) n count (n.choose 2))

/-- Transfer one unit from a longer cycle to a shorter cycle, fixing the other lengths. -/
def H2 : Prop :=
  ∀ n, Odd n → 5 ≤ n → ∀ a b r,
    (n + 5) / 2 < a → a ≤ b → b < n →
    Admissible ((n + 5) / 2) n (n.choose 2) (a ::ₘ b ::ₘ r) →
    Realizable n ((a - 1) ::ₘ (b + 1) ::ₘ r) → Realizable n (a ::ₘ b ::ₘ r)

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1.H2 := by
  intro h1 h2 n hn h5 m hbounds hshort hsum
  apply of_endpoints_and_balance (Realizable n) _ (h2 n hn h5) m
    ⟨hbounds, hshort, hsum⟩
  intro t ht he
  obtain ⟨x, hx, hlt⟩ := ht.2.1
  have hwidth := lt_of_le_of_lt (ht.1 x hx).1 hlt
  obtain ⟨hlo, hhi⟩ := card_mul_bounds ht
  rw [eq_endpointLengths hwidth ht.1 he, ht.2.2]
  exact h1 n hn h5 t.card hlo hhi

end OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1_H2_R2
