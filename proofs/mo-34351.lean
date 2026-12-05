import OMAStatements.S_mo_34351

namespace OMA.P_mo_34351

open MeasureTheory

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, ← mul_assoc]
  · norm_num [ENNReal.inv_mul_cancel]

lemma integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  have hi : ∀ ν : Measure Bool, IsFiniteMeasure ν → Integrable f ν := fun ν _ => Integrable.of_finite
  rw [coin, integral_smul_measure, integral_add_measure (hi _ inferInstance) (hi _ inferInstance),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

end OMA.P_mo_34351

open OMA.P_mo_34351 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34351.main) := by
  intro H
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have h := H Bool coin X X 1 (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
  simp only [integral_coin] at h
  simp only [X, if_true, if_false, Bool.false_eq_true, one_mul, add_zero, Real.exp_zero] at h
  have he : Real.exp (1 + 1) = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
  have h1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  rw [he] at h
  nlinarith
