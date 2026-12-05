import OMAStatements.S_mo_354803

/-!
# Logarithm of the Fourier transform (mo-354803)

The Fourier transform `F` on `L²(ℝ)` satisfies `F ^ 4 = 1`: on Schwartz functions `𝓕 (𝓕 f) x = f (-x)`
by Fourier inversion, and Schwartz functions are dense in `L²`. So the spectrum of `F` lies in the
fourth roots of unity, where the principal logarithm agrees with the cubic of the question. The
continuous functional calculus of the normal (unitary) operator `F` then gives `log F = L`, and
`exp L = exp (log F) = F`. The argument follows the answers at
https://mathoverflow.net/questions/354803 (spectrum in the fourth roots of unity, `F ^ 4 = I`).
-/

open MeasureTheory FourierTransform OMA.S_mo_354803

theorem Mo354803.fourier_fourier_schwartz (f : SchwartzMap ℝ ℂ) (x : ℝ) : 𝓕 (𝓕 f) x = f (-x) := by
  have h := congrArg (fun g : SchwartzMap ℝ ℂ => g (-x)) (SchwartzMap.fourierInv_apply_eq (𝓕 f))
  simp only [FourierTransform.fourierInv_fourier_eq] at h
  rw [h]
  simp

theorem Mo354803.fourier_four_schwartz (f : SchwartzMap ℝ ℂ) : 𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
  ext x
  rw [Mo354803.fourier_fourier_schwartz, Mo354803.fourier_fourier_schwartz, neg_neg]

theorem Mo354803.F_pow_four : F ^ 4 = 1 := by
  apply ContinuousLinearMap.coeFn_injective
  apply (SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := ℝ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer (F ^ 4).continuous (1 : L2 →L[ℂ] L2).continuous
  funext f
  simp [F, pow_succ, FourierTransform.fourierCLM_apply, Mo354803.fourier_four_schwartz]

theorem Mo354803.F_normal : IsStarNormal F :=
  isStarNormal_of_mem_unitary (Unitary.linearIsometryEquiv.symm (Lp.fourierTransformₗᵢ ℝ ℂ)).2

theorem Mo354803.spec_F {z : ℂ} (hz : z ∈ spectrum ℂ F) : z ^ 4 = 1 := by
  rcases subsingleton_or_nontrivial (L2 →L[ℂ] L2) with h | h
  · rw [spectrum.of_subsingleton] at hz
    exact absurd hz (Set.notMem_empty z)
  · have := spectrum.pow_mem_pow F 4 hz
    rw [Mo354803.F_pow_four, spectrum.one_eq] at this
    exact this

theorem Mo354803.four_roots {z : ℂ} (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have h : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    have : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = z ^ 4 - 1 := by
      linear_combination (-(z ^ 2 - 1)) * Complex.I_sq
    rw [this, hz, sub_self]
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))

/-- The cubic polynomial of the question. -/
noncomputable def Mo354803.q : Polynomial ℂ :=
  Polynomial.C ((1 / 4 : ℂ) * Complex.I * Real.pi) *
    (1 - Polynomial.C (1 + Complex.I) * Polynomial.X + Polynomial.X ^ 2
      - Polynomial.C (1 - Complex.I) * Polynomial.X ^ 3)

theorem Mo354803.aeval_q : Polynomial.aeval F Mo354803.q = L := by
  simp [Mo354803.q, L, Algebra.smul_def]

theorem Mo354803.q_eval (z : ℂ) : Mo354803.q.eval z =
    ((1 / 4 : ℂ) * Complex.I * Real.pi) * (1 - (1 + Complex.I) * z + z ^ 2 - (1 - Complex.I) * z ^ 3) := by
  simp [Mo354803.q]

theorem Mo354803.log_eq_q {z : ℂ} (hz : z ^ 4 = 1) : Complex.log z = Mo354803.q.eval z := by
  have hI := Complex.I_sq
  rw [Mo354803.q_eval]
  rcases Mo354803.four_roots hz with rfl | rfl | rfl | rfl
  · rw [Complex.log_one]; ring
  · rw [Complex.log_neg_one]; ring
  · rw [Complex.log_I]
    linear_combination ((1 / 4 : ℂ) * Complex.I * Real.pi * (1 - Complex.I ^ 2 + Complex.I)) * hI
  · rw [Complex.log_neg_I]
    linear_combination ((1 / 4 : ℂ) * Complex.I * Real.pi * (Complex.I ^ 2 - 3 - Complex.I)) * hI

theorem Mo354803.cfc_log_F : cfc Complex.log F = L := by
  have hn := Mo354803.F_normal
  rw [← Mo354803.aeval_q, ← cfc_polynomial Mo354803.q F hn]
  exact cfc_congr fun z hz => Mo354803.log_eq_q (Mo354803.spec_F hz)

theorem Mo354803.spec_finite : (spectrum ℂ F).Finite := by
  apply Set.Finite.subset (s := {1, -1, Complex.I, -Complex.I}) (by simp)
  intro z hz
  simpa using Mo354803.four_roots (Mo354803.spec_F hz)

theorem Mo354803.exp_L : NormedSpace.exp L = F := by
  have hn := Mo354803.F_normal
  have hc : ContinuousOn Complex.log (spectrum ℂ F) := Mo354803.spec_finite.continuousOn _
  rw [← Mo354803.cfc_log_F, ← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate Complex.log F),
    ← cfc_comp' Complex.exp Complex.log F (Complex.continuous_exp.continuousOn) hc hn]
  conv_rhs => rw [← cfc_id' ℂ F hn]
  apply cfc_congr
  intro z hz
  have h4 := Mo354803.spec_F hz
  have : z ≠ 0 := by
    rintro rfl
    simp at h4
  exact Complex.exp_log this

theorem OMA.solution : type_of% @OMA.S_mo_354803.main :=
  ⟨Mo354803.cfc_log_F, Mo354803.exp_L⟩
