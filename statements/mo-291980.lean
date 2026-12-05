import Mathlib

/-! # How should I try to imagine exotic smoothness in R4?
https://mathoverflow.net/questions/291980

A lower-dimensional analogy in the ambient category: a straight line and a
V-shaped line in the plane are ambiently homeomorphic, but not ambiently
smoothly equivalent. This models the distinction between topological and
smooth equivalence, not the existence of an exotic abstract smooth line.
-/
namespace OMA.S_mo_291980
open scoped ContDiff

theorem main :
    (∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      h '' {p : ℝ × ℝ | p.2 = 0} = {p : ℝ × ℝ | p.2 = |p.1|}) ∧
    ¬ (∃ h : (ℝ × ℝ) ≃ (ℝ × ℝ),
      ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧
      h '' {p : ℝ × ℝ | p.2 = 0} = {p : ℝ × ℝ | p.2 = |p.1|}) := by sorry

end OMA.S_mo_291980
