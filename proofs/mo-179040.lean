import OMAStatements.S_mo_179040
import Mathlib

namespace OMA.P179040

open MeasureTheory Complex

noncomputable def U : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

lemma U_prob : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)

lemma U_noAtoms : NullSingletonClass U := by
  constructor
  intro x
  simp [U]

lemma U_symm : U.map (fun x => -x) = U := by
  have key : (volume.restrict (Set.Icc (-1 : ℝ) 1)).map (fun x => -x)
      = volume.restrict (Set.Icc (-1 : ℝ) 1) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [Measure.restrict_map measurable_neg measurableSet_Icc]
    congr 2
    ext x
    simp only [Set.mem_Icc, Set.mem_preimage]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [U, Measure.map_smul, key]

lemma charFun_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    charFun ((ν.prod ν).map (fun p => p.1 - p.2)) t = charFun ν t * charFun ν (-t) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have : ∀ p : ℝ × ℝ, cexp (↑t * ↑(p.1 - p.2) * I) = cexp (↑t * ↑p.1 * I) * cexp (↑(-t) * ↑p.2 * I) := by
    intro p
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [this]
  rw [charFun_apply_real, charFun_apply_real]
  exact integral_prod_mul (μ := ν) (ν := ν) (fun x : ℝ => cexp (↑t * ↑x * I)) (fun y : ℝ => cexp (↑(-t) * ↑y * I))

lemma charFun_U : charFun U 4 = (Real.sin 4 / 4 : ℝ) := by
  rw [charFun_apply_real, U, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have := integral_exp_mul_complex (a := -1) (b := 1) (c := (4 : ℂ) * I) (by simp)
  simp only [mul_comm _ I, ← mul_assoc] at this ⊢
  push_cast at this ⊢
  rw [this]
  have hs : cexp (I * 4) - cexp (-(I * 4)) = 2 * I * Complex.sin 4 := by
    rw [Complex.sin]
    have : I * I = -1 := Complex.I_mul_I
    ring_nf
    rw [Complex.I_sq]
    ring_nf
  rw [mul_one, mul_neg_one, hs, ENNReal.toReal_inv, Complex.real_smul]
  have hI : I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp
  simp

end OMA.P179040

open OMA.P179040 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179040.main) := by
  intro h
  obtain ⟨ν, ⟨hp, -, -⟩, hν⟩ := h U ⟨U_prob, U_noAtoms, U_symm⟩
  have h1 := charFun_sub ν 4
  rw [hν, charFun_U, charFun_neg] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.mul_conj] at h2
  simp only [Complex.ofReal_re] at h2
  have h3 : 0 ≤ Complex.normSq (charFun ν 4) := Complex.normSq_nonneg _
  have h4 : Real.sin 4 < 0 := by
    have : Real.sin 4 = - Real.sin (4 - Real.pi) := by
      rw [Real.sin_sub_pi]; ring
    rw [this, neg_lt_zero]
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [Real.pi_lt_four]
    · linarith [Real.pi_gt_three]
  linarith
