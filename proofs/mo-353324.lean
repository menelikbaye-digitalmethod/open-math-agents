import OMAStatements.S_mo_353324

open WeakDual OMA.S_mo_353324
open scoped NNReal

namespace OMA.X_mo_353324

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- An upper bound for the Gelfand transform of an inverse gives a ball of units. -/
theorem isUnit_of_close (u : Aˣ) (x : A) (M : ℝ≥0)
    (hM : ‖gelfandTransform ℂ A (↑(u⁻¹) : A)‖₊ ≤ M)
    (hclose : ‖x - (u : A)‖ * (‖(1 : A)‖ * (M : ℝ)) < 1) : IsUnit x := by
  by_contra h
  obtain ⟨χ, hχ⟩ := CharacterSpace.exists_apply_eq_zero h
  have hval : ‖χ (u : A)‖ ≤ ‖x - (u : A)‖ * ‖(1 : A)‖ := by
    simpa only [map_sub, hχ, zero_sub, norm_neg] using
      AlgHom.norm_apply_le_self_mul_norm_one χ (x - (u : A))
  have hinv : ‖χ (↑(u⁻¹) : A)‖ ≤ (M : ℝ) :=
    (ContinuousMap.norm_coe_le_norm (gelfandTransform ℂ A (↑(u⁻¹) : A)) χ).trans hM
  have hprod : χ (u : A) * χ (↑(u⁻¹) : A) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine (lt_irrefl (1 : ℝ)) ?_
  calc
    (1 : ℝ) = ‖χ (u : A) * χ (↑(u⁻¹) : A)‖ := by rw [hprod, norm_one]
    _ ≤ (‖x - (u : A)‖ * ‖(1 : A)‖) * (M : ℝ) := by
      rw [norm_mul]
      exact mul_le_mul hval hinv (norm_nonneg _) (by positivity)
    _ < 1 := by rwa [mul_assoc]

/-- Applying uniform openness near a unit and its normalized inverse forces
an upper bound on the inverse norm. -/
theorem bounded_inverses (hopen : UniformlyOpenMul A) (M : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ u : Aˣ, ‖gelfandTransform ℂ A (↑(u⁻¹) : A)‖₊ ≤ M →
      ‖(↑(u⁻¹) : A)‖₊ ≤ D := by
  let K : ℝ := ‖(1 : A)‖ * (M : ℝ)
  have hK : 0 ≤ K := by positivity
  let ε : ℝ := 1 / (2 * (K + 1))
  have hden : 0 < 2 * (K + 1) := by positivity
  have hε : 0 < ε := by positivity
  have hε₁ : ε < 1 := (div_lt_one₀ hden).2 (by linarith)
  have hεK : ε * K < 1 := by
    change (1 / (2 * (K + 1))) * K < 1
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_lt_one₀ hden).2 (by linarith)
  obtain ⟨δ, hδ, hδopen⟩ := hopen ε hε
  let D : ℝ≥0 := ⟨‖(1 : A)‖ / δ, by positivity⟩
  refine ⟨D, fun u hu => le_of_not_gt fun hlarge => ?_⟩
  let r : ℝ := ‖(↑(u⁻¹) : A)‖
  have hrlarge : ‖(1 : A)‖ / δ < r := hlarge
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hrlarge
  let b : A := Complex.ofReal r⁻¹ • (↑(u⁻¹) : A)
  have hb : ‖b‖ = 1 := by
    dsimp only [b]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hnormprod : ‖(u : A) * b‖ < δ := by
    dsimp only [b]
    rw [Algebra.mul_smul_comm, Units.mul_inv, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hr).2 (by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).1 hrlarge)
  obtain ⟨x, y, hx, hy, hxy⟩ := hδopen u b 0 (by simpa only [zero_sub, norm_neg] using hnormprod)
  have hxunit := isUnit_of_close u x M hu ((mul_le_mul_of_nonneg_right hx.le hK).trans_lt hεK)
  have hyzero : y = 0 := hxunit.mul_right_injective (by simpa only [mul_zero] using hxy)
  rw [hyzero, zero_sub, norm_neg, hb] at hy
  exact (not_lt_of_ge hε₁.le) hy

end OMA.X_mo_353324

open OMA.X_mo_353324 in
theorem OMA.solution : type_of% @OMA.S_mo_353324.main := by
  intro A _ _ _ _ hopen
  choose D hD using bounded_inverses hopen
  exact ⟨fun _ M => D M, fun u => hD _ u le_rfl⟩
