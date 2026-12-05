import Mathlib

namespace OMA.S_mo_215575

noncomputable def fz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

noncomputable def fbarz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

noncomputable def beltrami (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fbarz f z / fz f z

theorem main :
    ∀ (f φ : ℂ → ℂ) (z : ℂ),
    DifferentiableAt ℝ f (φ z) →
    DifferentiableAt ℝ φ z →
    (∀ w : ℂ, fderiv ℝ φ z (Complex.I * w) = Complex.I * fderiv ℝ φ z w) →
    fderiv ℝ φ z 1 ≠ 0 →
    fz f (φ z) ≠ 0 →
    beltrami (f ∘ φ) z =
      beltrami f (φ z) * star (fderiv ℝ φ z 1) / (fderiv ℝ φ z 1) := by
  sorry

end OMA.S_mo_215575
