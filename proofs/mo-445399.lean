import OMAStatements.S_mo_445399

/-!
# Proof of mo-445399: The Fourier transform of a Dirac measure

Integrating `x ↦ exp (-((ξ * x : ℝ) : ℂ) * I)` against `Measure.dirac a` evaluates the
integrand at `a`, giving `exp (-((ξ * a : ℝ) : ℂ) * I)`, which lies on the unit circle and
therefore has norm `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445399.main := by
  intro a ξ
  have hint :
      (∫ x : ℝ, Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I) ∂MeasureTheory.Measure.dirac a) =
        Complex.exp (-((ξ * a : ℝ) : ℂ) * Complex.I) := by
    rw [MeasureTheory.integral_dirac]
  refine ⟨hint, ?_⟩
  rw [hint]
  have harg : -((ξ * a : ℝ) : ℂ) * Complex.I = (((-(ξ * a) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (-(ξ * a))
