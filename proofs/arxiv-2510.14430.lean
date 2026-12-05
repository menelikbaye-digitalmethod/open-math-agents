import OMAStatements.S_arxiv_2510_14430
import Mathlib

/-!
# Disproof of arxiv-2510.14430
-/

namespace OMA.P_arxiv_2510_14430

open OMA.S_arxiv_2510_14430
open MeasureTheory ProbabilityTheory

noncomputable section

def lam0 : Fin 3 → ℝ := ![6, 2, 1]
def mu0 : Fin 3 → ℝ := ![0, 1, 1]
def sig0 : ℝ := 1 / 10000

lemma lam0_strictAnti : StrictAnti lam0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [lam0]
  all_goals norm_num

lemma lam0_pos : ∀ i : Fin 3, 0 < lam0 i := by
  intro i
  fin_cases i <;> simp [lam0]

def denom (y : Fin 3 → ℝ) : ℝ :=
  192 * y 0 ^ 2 * y 1 ^ 2 + 150 * y 0 ^ 2 * y 2 ^ 2 + 2 * y 1 ^ 2 * y 2 ^ 2

lemma denom_nonneg (y : Fin 3 → ℝ) : 0 ≤ denom y := by
  dsimp only [denom]
  positivity

def traceNum (y : Fin 3 → ℝ) : ℝ :=
  let u := y 0 ^ 2
  let v := y 1 ^ 2
  let w := y 2 ^ 2
  let a := 192 * u * v + 150 * u * w
  let b := 2 * v * w
  let p0 := a
  let p1 := 192 * u * v + b
  let p2 := 150 * u * w + b
  let w0 := a - 9 * b
  let w1 := 192 * u * v + 250 * u * w + b
  let w2 := 112 * u * v + 150 * u * w + b
  let d := a + b
  ((d - 2 * p0) * w0 + 2 * p0 * d) +
    ((d - 2 * p1) * w1 + 2 * p1 * d) +
    ((d - 2 * p2) * w2 + 2 * p2 * d)

def traceFormula (y : Fin 3 → ℝ) : ℝ :=
  if denom y = 0 then 0 else traceNum y / (denom y) ^ 2

lemma trace_plsJac_eq (y : Fin 3 → ℝ) :
    Matrix.trace (plsJac 3 2 lam0 y) = traceFormula y := by
  let K := plsK 3 2 lam0 y
  let A := Matrix.transpose K * Matrix.diagonal lam0 * K
  have hA00 : A 0 0 = 6 * y 0 ^ 2 + 2 * y 1 ^ 2 + y 2 ^ 2 := by
    simp [A, K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hA01 : A 0 1 = 36 * y 0 ^ 2 + 4 * y 1 ^ 2 + y 2 ^ 2 := by
    simp [A, K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hA10 : A 1 0 = 36 * y 0 ^ 2 + 4 * y 1 ^ 2 + y 2 ^ 2 := by
    simp [A, K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hA11 : A 1 1 = 216 * y 0 ^ 2 + 8 * y 1 ^ 2 + y 2 ^ 2 := by
    simp [A, K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hdet : A.det = denom y := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]
    dsimp only [denom]
    ring
  by_cases hd : denom y = 0
  · have hinv0 : A⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet, hd, Ring.inverse_zero, zero_smul]
    have hP0 : plsP 3 2 lam0 y = 0 := by
      simp [plsP, show Matrix.transpose (plsK 3 2 lam0 y) * Matrix.diagonal lam0 *
        plsK 3 2 lam0 y = A from rfl, hinv0]
    have hQ0 : plsQ 3 2 lam0 y = 0 := by
      simp [plsQ, show Matrix.transpose (plsK 3 2 lam0 y) * Matrix.diagonal lam0 *
        plsK 3 2 lam0 y = A from rfl, hinv0]
    have hJ0 : plsJac 3 2 lam0 y = 0 := by
      simp [plsJac, plsOmega, hP0, hQ0]
    simp [traceFormula, hd, hJ0]
  · have hA_inv : A⁻¹ = (denom y)⁻¹ •
        !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
      apply Matrix.inv_eq_left_inv
      have hdet_ne : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
        rwa [← Matrix.det_fin_two, hdet]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ← hdet, Matrix.det_fin_two]
        field_simp
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ← hdet, Matrix.det_fin_two]
        field_simp
        ring
    have hP00 : plsP 3 2 lam0 y 0 0 =
        (192 * y 0 ^ 2 * y 1 ^ 2 + 150 * y 0 ^ 2 * y 2 ^ 2) / denom y := by
      simp only [plsP]
      change (Matrix.diagonal lam0 * K * A⁻¹ * Matrix.transpose K) 0 0 = _
      rw [hA_inv]
      simp [K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        hA00, hA01, hA10, hA11]
      field_simp
      ring
    have hP11 : plsP 3 2 lam0 y 1 1 =
        (192 * y 0 ^ 2 * y 1 ^ 2 + 2 * y 1 ^ 2 * y 2 ^ 2) / denom y := by
      simp only [plsP]
      change (Matrix.diagonal lam0 * K * A⁻¹ * Matrix.transpose K) 1 1 = _
      rw [hA_inv]
      simp [K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        hA00, hA01, hA10, hA11]
      field_simp
      ring
    have hP22 : plsP 3 2 lam0 y 2 2 =
        (150 * y 0 ^ 2 * y 2 ^ 2 + 2 * y 1 ^ 2 * y 2 ^ 2) / denom y := by
      simp only [plsP]
      change (Matrix.diagonal lam0 * K * A⁻¹ * Matrix.transpose K) 2 2 = _
      rw [hA_inv]
      simp [K, plsK, vandermonde, lam0, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        hA00, hA01, hA10, hA11]
      field_simp
      ring
    have hW0 : plsOmega 3 2 lam0 y 0 =
        (192 * y 0 ^ 2 * y 1 ^ 2 + 150 * y 0 ^ 2 * y 2 ^ 2 - 18 * y 1 ^ 2 * y 2 ^ 2) /
          denom y := by
      simp only [plsOmega, plsQ]
      change (Matrix.mulVec (Matrix.diagonal lam0 * vandermonde 3 2 lam0 * A⁻¹ *
        Matrix.transpose (vandermonde 3 2 lam0) * Matrix.diagonal (fun i => y i ^ 2))
        (fun _ => 1)) 0 = _
      rw [hA_inv]
      simp [vandermonde, lam0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, hA00, hA01, hA10, hA11]
      field_simp
      ring
    have hW1 : plsOmega 3 2 lam0 y 1 =
        (192 * y 0 ^ 2 * y 1 ^ 2 + 250 * y 0 ^ 2 * y 2 ^ 2 + 2 * y 1 ^ 2 * y 2 ^ 2) /
          denom y := by
      simp only [plsOmega, plsQ]
      change (Matrix.mulVec (Matrix.diagonal lam0 * vandermonde 3 2 lam0 * A⁻¹ *
        Matrix.transpose (vandermonde 3 2 lam0) * Matrix.diagonal (fun i => y i ^ 2))
        (fun _ => 1)) 1 = _
      rw [hA_inv]
      simp [vandermonde, lam0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, hA00, hA01, hA10, hA11]
      field_simp
      ring
    have hW2 : plsOmega 3 2 lam0 y 2 =
        (112 * y 0 ^ 2 * y 1 ^ 2 + 150 * y 0 ^ 2 * y 2 ^ 2 + 2 * y 1 ^ 2 * y 2 ^ 2) /
          denom y := by
      simp only [plsOmega, plsQ]
      change (Matrix.mulVec (Matrix.diagonal lam0 * vandermonde 3 2 lam0 * A⁻¹ *
        Matrix.transpose (vandermonde 3 2 lam0) * Matrix.diagonal (fun i => y i ^ 2))
        (fun _ => 1)) 2 = _
      rw [hA_inv]
      simp [vandermonde, lam0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, hA00, hA01, hA10, hA11]
      field_simp
      ring
    have htr : Matrix.trace (plsJac 3 2 lam0 y) =
        ((1 - 2 * plsP 3 2 lam0 y 0 0) * plsOmega 3 2 lam0 y 0 + 2 * plsP 3 2 lam0 y 0 0) +
        ((1 - 2 * plsP 3 2 lam0 y 1 1) * plsOmega 3 2 lam0 y 1 + 2 * plsP 3 2 lam0 y 1 1) +
        ((1 - 2 * plsP 3 2 lam0 y 2 2) * plsOmega 3 2 lam0 y 2 + 2 * plsP 3 2 lam0 y 2 2) := by
      simp [plsJac, Matrix.trace, Fin.sum_univ_three, Matrix.mul_diagonal]
    rw [htr, hP00, hP11, hP22, hW0, hW1, hW2, traceFormula, if_neg hd]
    field_simp
    dsimp only [traceNum, denom]
    ring

lemma traceFormula_abs_le (y : Fin 3 → ℝ) : |traceFormula y| ≤ 18 := by
  dsimp only [traceFormula]
  by_cases hd : denom y = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hd_pos : 0 < denom y := lt_of_le_of_ne (denom_nonneg y) (Ne.symm hd)
    have hd2_pos : 0 < (denom y) ^ 2 := sq_pos_of_pos hd_pos
    rw [abs_div, abs_of_pos hd2_pos, div_le_iff₀ hd2_pos]
    dsimp only [traceNum, denom]
    have hu : 0 ≤ y 0 ^ 2 := sq_nonneg _
    have hv : 0 ≤ y 1 ^ 2 := sq_nonneg _
    have hw : 0 ≤ y 2 ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hu hv, mul_nonneg hu hw, mul_nonneg hv hw]

def goodBox : Set (Fin 3 → ℝ) :=
  {y | |y 0| ≤ 1 / 100 ∧ |y 1 - 1| ≤ 1 / 10 ∧ |y 2 - 1| ≤ 1 / 10}

lemma traceFormula_le_on_box {y : Fin 3 → ℝ} (hy : y ∈ goodBox) :
    traceFormula y ≤ -3 := by
  rcases hy with ⟨hy0, hy1, hy2⟩
  have hu0 : 0 ≤ y 0 ^ 2 := sq_nonneg _
  have hu1 : y 0 ^ 2 ≤ 1 / 10000 := by
    have := abs_le.mp hy0
    nlinarith
  have hv0 : 81 / 100 ≤ y 1 ^ 2 := by
    have := abs_le.mp hy1
    nlinarith
  have hv1 : y 1 ^ 2 ≤ 121 / 100 := by
    have := abs_le.mp hy1
    nlinarith
  have hw0 : 81 / 100 ≤ y 2 ^ 2 := by
    have := abs_le.mp hy2
    nlinarith
  have hw1 : y 2 ^ 2 ≤ 121 / 100 := by
    have := abs_le.mp hy2
    nlinarith
  have hd_pos : 0 < denom y := by
    dsimp only [denom]
    nlinarith
  have hd_ne : denom y ≠ 0 := ne_of_gt hd_pos
  simp only [traceFormula, hd_ne, ↓reduceIte]
  rw [div_le_iff₀ (sq_pos_of_pos hd_pos)]
  dsimp only [traceNum, denom]
  set u := y 0 ^ 2
  set v := y 1 ^ 2
  set w := y 2 ^ 2
  have huv : 0 ≤ u * v := mul_nonneg hu0 (by linarith)
  have huw : 0 ≤ u * w := mul_nonneg hu0 (by linarith)
  have hvw : (81 / 100 : ℝ) * (81 / 100) ≤ v * w := by nlinarith
  have ha : 192 * u * v + 150 * u * w ≤ (1 / 20 : ℝ) * (2 * v * w) := by nlinarith
  nlinarith

lemma measurable_traceFormula : Measurable traceFormula := by
  have hcont_d : Continuous denom := by
    unfold denom
    fun_prop
  have hcont_n : Continuous traceNum := by
    unfold traceNum
    fun_prop
  have hs : MeasurableSet {y : Fin 3 → ℝ | denom y = 0} :=
    (isClosed_eq hcont_d continuous_const).measurableSet
  exact Measurable.ite hs measurable_const (hcont_n.measurable.div (hcont_d.pow 2).measurable)

lemma measurableSet_goodBox : MeasurableSet goodBox := by
  have h0 : MeasurableSet {y : Fin 3 → ℝ | |y 0| ≤ 1 / 100} :=
    (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).measurableSet
  have h1 : MeasurableSet {y : Fin 3 → ℝ | |y 1 - 1| ≤ 1 / 10} :=
    (isClosed_le (continuous_abs.comp ((continuous_apply 1).sub continuous_const))
      continuous_const).measurableSet
  have h2 : MeasurableSet {y : Fin 3 → ℝ | |y 2 - 1| ≤ 1 / 10} :=
    (isClosed_le (continuous_abs.comp ((continuous_apply 2).sub continuous_const))
      continuous_const).measurableSet
  exact h0.inter (h1.inter h2)

lemma disproof_aux : ¬ type_of% @OMA.S_arxiv_2510_14430.main := by
  intro hmain
  have hgdof := hmain 3 2 (by norm_num) (by norm_num) lam0 mu0 lam0_strictAnti lam0_pos
    sig0 (by dsimp [sig0]; norm_num)
  let ν : Measure (Fin 3 → ℝ) := plsMeasure 3 lam0 mu0 sig0
  have : IsProbabilityMeasure ν := by
    dsimp only [ν, plsMeasure]
    infer_instance
  let coordMeas : Fin 3 → Measure ℝ := fun i =>
    gaussianReal (mu0 i) (sig0 ^ 2 * lam0 i).toNNReal
  have h_compl_bound : (ν goodBoxᶜ).toReal ≤ 1 / 1000 := by
    have hsub : goodBoxᶜ ⊆
        (Function.eval 0 ⁻¹' {x : ℝ | 1 / 100 ≤ |x - mu0 0|}) ∪
        ((Function.eval 1 ⁻¹' {x : ℝ | 1 / 10 ≤ |x - mu0 1|}) ∪
         (Function.eval 2 ⁻¹' {x : ℝ | 1 / 10 ≤ |x - mu0 2|})) := by
      intro y hy
      change ¬ (|y 0| ≤ 1 / 100 ∧ |y 1 - 1| ≤ 1 / 10 ∧ |y 2 - 1| ≤ 1 / 10) at hy
      rw [not_and_or, not_and_or, not_le, not_le, not_le] at hy
      rcases hy with h0 | h1 | h2
      · exact Or.inl (by simpa [mu0] using h0.le)
      · exact Or.inr (Or.inl (by simpa [mu0] using h1.le))
      · exact Or.inr (Or.inr (by simpa [mu0] using h2.le))
    have hcheb : ∀ (i : Fin 3) (c : ℝ), 0 < c →
        ν (Function.eval i ⁻¹' {x : ℝ | c ≤ |x - mu0 i|}) ≤
          ENNReal.ofReal ((sig0 ^ 2 * lam0 i) / c ^ 2) := by
      intro i c hc
      have hm : MeasurableSet {x : ℝ | c ≤ |x - mu0 i|} :=
        (isClosed_le continuous_const
          (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
      have hmp := measurePreserving_eval coordMeas i
      change (Measure.pi coordMeas) (Function.eval i ⁻¹' {x : ℝ | c ≤ |x - mu0 i|}) ≤ _
      rw [hmp.measure_preimage hm.nullMeasurableSet]
      have hch := meas_ge_le_variance_div_sq (μ := coordMeas i) (X := id)
        (memLp_id_gaussianReal 2) hc
      dsimp only [coordMeas, id_eq] at hch
      rw [integral_id_gaussianReal, variance_id_gaussianReal] at hch
      have hnn : 0 ≤ sig0 ^ 2 * lam0 i := mul_nonneg (sq_nonneg _) (lam0_pos i).le
      simpa [Real.coe_toNNReal _ hnn] using hch
    have h0 := hcheb 0 (1 / 100) (by norm_num)
    have h1 := hcheb 1 (1 / 10) (by norm_num)
    have h2 := hcheb 2 (1 / 10) (by norm_num)
    have h_union : ν goodBoxᶜ ≤
        ENNReal.ofReal ((sig0 ^ 2 * lam0 0) / (1 / 100) ^ 2) +
        (ENNReal.ofReal ((sig0 ^ 2 * lam0 1) / (1 / 10) ^ 2) +
         ENNReal.ofReal ((sig0 ^ 2 * lam0 2) / (1 / 10) ^ 2)) := by
      calc ν goodBoxᶜ
          ≤ ν ((Function.eval 0 ⁻¹' {x : ℝ | 1 / 100 ≤ |x - mu0 0|}) ∪
              ((Function.eval 1 ⁻¹' {x : ℝ | 1 / 10 ≤ |x - mu0 1|}) ∪
               (Function.eval 2 ⁻¹' {x : ℝ | 1 / 10 ≤ |x - mu0 2|}))) := measure_mono hsub
        _ ≤ ν (Function.eval 0 ⁻¹' {x : ℝ | 1 / 100 ≤ |x - mu0 0|}) +
            (ν (Function.eval 1 ⁻¹' {x : ℝ | 1 / 10 ≤ |x - mu0 1|}) +
             ν (Function.eval 2 ⁻¹' {x : ℝ | 1 / 10 ≤ |x - mu0 2|})) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ ≤ _ := add_le_add h0 (add_le_add h1 h2)
    have h_sum_real : (sig0 ^ 2 * lam0 0) / (1 / 100) ^ 2 +
        ((sig0 ^ 2 * lam0 1) / (1 / 10) ^ 2 + (sig0 ^ 2 * lam0 2) / (1 / 10) ^ 2) ≤ 1 / 1000 := by
      simp [sig0, lam0]
      norm_num
    have h_enn : ν goodBoxᶜ ≤ ENNReal.ofReal (1 / 1000) := by
      refine h_union.trans ?_
      rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (sq_nonneg _) (lam0_pos 1).le) (sq_nonneg _))
            (div_nonneg (mul_nonneg (sq_nonneg _) (lam0_pos 2).le) (sq_nonneg _)),
          ← ENNReal.ofReal_add (div_nonneg (mul_nonneg (sq_nonneg _) (lam0_pos 0).le) (sq_nonneg _))
            (add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (lam0_pos 1).le) (sq_nonneg _))
              (div_nonneg (mul_nonneg (sq_nonneg _) (lam0_pos 2).le) (sq_nonneg _)))]
      exact ENNReal.ofReal_le_ofReal h_sum_real
    calc (ν goodBoxᶜ).toReal
        ≤ (ENNReal.ofReal (1 / 1000 : ℝ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
      _ = 1 / 1000 := ENNReal.toReal_ofReal (by norm_num)
  have hint : Integrable (fun y => Matrix.trace (plsJac 3 2 lam0 y)) ν := by
    have h_eq : (fun y => Matrix.trace (plsJac 3 2 lam0 y)) = traceFormula :=
      funext trace_plsJac_eq
    rw [h_eq]
    exact Integrable.of_bound measurable_traceFormula.aestronglyMeasurable 18
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using traceFormula_abs_le y)
  have hsplit : plsGDoF 3 2 lam0 mu0 sig0 =
      (∫ y in goodBox, Matrix.trace (plsJac 3 2 lam0 y) ∂ν) +
      (∫ y in goodBoxᶜ, Matrix.trace (plsJac 3 2 lam0 y) ∂ν) := by
    dsimp only [plsGDoF, ν]
    exact (integral_add_compl measurableSet_goodBox hint).symm
  have hbox_int : ∫ y in goodBox, Matrix.trace (plsJac 3 2 lam0 y) ∂ν ≤
      (-3 : ℝ) * (ν goodBox).toReal := by
    have hmono := setIntegral_mono_on hint.integrableOn (integrableOn_const (C := (-3 : ℝ)))
      measurableSet_goodBox (fun y hy => by
        rw [trace_plsJac_eq]
        exact traceFormula_le_on_box hy)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hcompl_int : ∫ y in goodBoxᶜ, Matrix.trace (plsJac 3 2 lam0 y) ∂ν ≤
      (18 : ℝ) * (ν goodBoxᶜ).toReal := by
    have hmono := setIntegral_mono_on hint.integrableOn (integrableOn_const (C := (18 : ℝ)))
      measurableSet_goodBox.compl (fun y _ => by
        rw [trace_plsJac_eq]
        exact (abs_le.mp (traceFormula_abs_le y)).2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hprob_sum : (ν goodBox).toReal + (ν goodBoxᶜ).toReal = 1 := by
    have h1 : ν goodBox + ν goodBoxᶜ = 1 := by
      rw [← measure_union disjoint_compl_right measurableSet_goodBox.compl,
        Set.union_compl_self, measure_univ]
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
  linarith

end

end OMA.P_arxiv_2510_14430

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_14430.main) :=
  OMA.P_arxiv_2510_14430.disproof_aux
