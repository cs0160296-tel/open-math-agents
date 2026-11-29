import Mathlib

/-!
# MathOverflow 447083: A cup minimizing average surface area during drainage

Source: https://mathoverflow.net/questions/447083
Credit: @cs0160296-tel

The question asks for a global minimum with volume fixed and height free.
We use equation (2) for the objective and the radius profile in the question
and the author's answer as the proposed minimizer. The radius is continuous
on the closed interval and continuously differentiable in its interior, so
the profile may have a vertical tangent at an endpoint. Both endpoint radii
may be zero, as in the proposed profile.
-/

namespace OMA.S_mo_447083

open MeasureTheory

noncomputable def volume (h : ℝ) (r : ℝ → ℝ) : ℝ :=
  Real.pi * (∫ z in 0..h, r z ^ 2)

noncomputable def lateralIntegrand (h : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  r s * (∫ z in s..h, r z ^ 2) * Real.sqrt (1 + deriv r s ^ 2)

noncomputable def averageArea (V h : ℝ) (r : ℝ → ℝ) : ℝ :=
  Real.pi * r 0 ^ 2 + Real.pi ^ 2 / V * (∫ s in 0..h, r s ^ 4) +
    2 * Real.pi ^ 2 / V * (∫ s in 0..h, lateralIntegrand h r s)

def Admissible (V h : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < h ∧ ContinuousOn r (Set.Icc 0 h) ∧ ContDiffOn ℝ 1 r (Set.Ioo 0 h) ∧
    (∀ z ∈ Set.Icc 0 h, 0 ≤ r z) ∧ (∀ z ∈ Set.Ioo 0 h, 0 < r z) ∧
    IntervalIntegrable (lateralIntegrand h r) MeasureTheory.volume 0 h ∧ volume h r = V

noncomputable def scale (V : ℝ) : ℝ := ((32 * V) / (81 * Real.pi)) ^ (1 / 3 : ℝ)

noncomputable def candidateHeight (V : ℝ) : ℝ := scale V * (9 / 2)

noncomputable def candidateRadius (V z : ℝ) : ℝ :=
  let t := z / scale V
  scale V * (Real.sqrt (3 / 2) * Real.sqrt t * (1 - 2 * t / 9))

theorem main : ∀ V : ℝ, 0 < V →
    Admissible V (candidateHeight V) (candidateRadius V) ∧
      ∀ (h : ℝ) (r : ℝ → ℝ), Admissible V h r →
        averageArea V (candidateHeight V) (candidateRadius V) ≤ averageArea V h r := by
  sorry

end OMA.S_mo_447083
