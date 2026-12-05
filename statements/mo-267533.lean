import Mathlib

namespace OMA.S_mo_267533

open Set

abbrev Parameter := ↥(Icc (0 : ℝ) 1)

noncomputable def partialY (F : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun z => F (x, z)) y

def CommonDomains (F : Parameter → ℝ × ℝ → ℝ) : Prop :=
  ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
    ∀ r, ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f U ∧ MapsTo f U V ∧
      f 0 = 0 ∧ ∀ x ∈ U, F r (x, f x) = 0

/-- A common derivative at the origin does not suffice. A uniform lower bound on
the vertical derivative over a box and uniform smallness along its horizontal axis do. -/
theorem main :
    (∃ F : Parameter → ℝ × ℝ → ℝ,
      (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0 ∧ partialY (F r) 0 0 = 1) ∧
      ¬ CommonDomains F) ∧
    (∀ (F : Parameter → ℝ × ℝ → ℝ) (ε δ m : ℝ),
      0 < ε → 0 < δ → 0 < m →
      (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0) →
      (∀ r x, |x| < ε → |F r (x, 0)| < m * δ) →
      (∀ r x y, |x| < ε → |y| ≤ δ → m ≤ partialY (F r) x y) →
      CommonDomains F) := by
  sorry

end OMA.S_mo_267533
