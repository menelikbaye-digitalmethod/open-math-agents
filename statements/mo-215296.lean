import Mathlib

/-!
# A symmetric pair of 2-by-2 correlation matrices

For 0<r<1, the matrices [[1,r],[r,1]] and [[1,-r],[-r,1]] are
positive definite and distinct. Their eigenvalues are 1±r in opposite
order, so they have the same distance from the identity in the formula of
the question. We formalize positive definiteness as explicit quadratic
forms, distinctness, and equality of the corresponding logarithmic
expressions; the spectral calculation itself is not formalized here.

Source: https://mathoverflow.net/questions/215296
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_215296

def R (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,r;r,1]
noncomputable def D (r : ℝ) : ℝ := Real.sqrt (Real.log (1+r)^2 + Real.log (1-r)^2)

theorem main : ∀ r : ℝ, 0 < r → r < 1 →
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 + 2*r*x*y + y^2) ∧
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 - 2*r*x*y + y^2) ∧
    R r ≠ R (-r) ∧ D r = D (-r) := by sorry

end OMA.S_mo_215296