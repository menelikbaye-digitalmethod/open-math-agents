import Mathlib

/-! # Bound on norm of the curvature from Chern class
Source: https://mathoverflow.net/questions/445170 -/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_445170

/-- Curvature coefficients in an oriented orthonormal tangent frame and a unitary bundle frame. -/
abbrev Curv := Fin 6 → Fin 6 → Fin 4 → Fin 4 → ℂ

/-- The coefficient of the Chern–Weil third Chern form in the oriented volume
form. The increasing triples select the size-three principal minors, the
permutations of three indices expand their determinants, and the permutations
of six indices compute the wedge products of the three two-forms. Each
antisymmetric coefficient array represents a two-form with a factor `1/2`. -/
noncomputable def c3Density (F : Curv) : ℂ :=
  ((Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8) *
    ∑ j : Fin 3 → Fin 4, if StrictMono j then
      ∑ p : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 6),
        (((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign s : ℤ) : ℂ)) *
          (F (s 0) (s 1) (j 0) (j (p 0)) *
           F (s 2) (s 3) (j 1) (j (p 1)) *
           F (s 4) (s 5) (j 2) (j (p 2)))
    else 0

/-- The curvature estimate in measurable orthonormal frames, using the
Chern–Weil integral identity as input. `r` can be the usual pointwise
Hilbert norm of the curvature (which bounds every frame coefficient).
The measure is the volume measure in the geometric application. -/
theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ {M : Type} [MeasurableSpace M] (μ : Measure M) (F : M → Curv)
      (r : M → ℝ) (c : ℤ),
      (∀ x a b i j, ‖F x a b i j‖ ≤ r x) →
      Integrable (fun x => r x ^ 3) μ →
      Integrable (fun x => c3Density (F x)) μ →
      (c : ℂ) = (∫ x, c3Density (F x) ∂μ) →
      |(c : ℝ)| ≤ C * ∫ x, r x ^ 3 ∂μ := by sorry

end OMA.S_mo_445170
