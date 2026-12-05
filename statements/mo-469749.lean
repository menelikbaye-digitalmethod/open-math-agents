import Mathlib

/-! # Logarithm map for groups defined over adelic ring
https://mathoverflow.net/questions/469749

Use the split diagonal torus of SL₂, identifying diag(t,t⁻¹) with t.
In this coordinate the simple coroot is s ↦ diag(s,s⁻¹), and the
real component of exp(u H) has first diagonal entry exp(u∞).
We use the real times finite presentation of the adeles of ℚ.
-/
namespace OMA.S_mo_469749
abbrev AdeleQ := ℝ × IsDedekindDomain.FiniteAdeleRing ℤ ℚ
/-- There is a torus element for which not even the necessary real-place
coordinate equation for a simple-coroot exponential can be satisfied. -/
theorem main : ∃ t : AdeleQˣ, ¬ ∃ u : AdeleQ, Real.exp u.1 = (t : AdeleQ).1 := by sorry
end OMA.S_mo_469749
