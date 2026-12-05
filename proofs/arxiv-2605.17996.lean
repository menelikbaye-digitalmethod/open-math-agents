import OMAStatements.S_arxiv_2605_17996
import Mathlib

open OMA.S_arxiv_2605_17996 MeasureTheory NormedSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_17996.main := by
  intro n m H P R X Y u ε T hT hH _ _ hinit hX hY hR t ht
  letI : NormedAlgebra ℚ (Space n →L[ℂ] Space n) := .restrictScalars ℚ ℂ _
  let A : (Space n →L[ℂ] Space n) := Complex.I • H
  let U (s : ℝ) := exp (s • A)
  have dU (s : ℝ) : HasDerivAt U (U s * A) s := hasDerivAt_exp_smul_const A s
  have hnorm (s : ℝ) (v : Space n) : ‖U s v‖ = ‖v‖ := by
    have hsk : s • A ∈ skewAdjoint (Space n →L[ℂ] Space n) := by
      unfold A
      rw [← smul_assoc]
      exact hH.smul_mem_skewAdjoint (skewAdjoint.smul_mem s Complex.conj_I)
    exact (U s).norm_map_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint hsk) v
  let f (s : ℝ) := U s (X s - Y s)
  let g (s : ℝ) := U s ((-Complex.I) • (H (Y s) - P (H (Y s))))
  have subI {s} (hs : s ∈ Set.uIcc 0 t) : s ∈ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hdiff (s : ℝ) (hs : s ∈ Set.uIcc 0 t) : HasDerivAt f (g s) s := by
    let res := ContinuousLinearMap.restrictScalarsL ℂ (Space n) (Space n) ℝ ℝ
    have dUr := res.hasFDerivAt.comp_hasDerivAt s (dU s)
    have h := dUr.clm_apply ((hX s (subI hs)).sub (hY s (subI hs)))
    apply h.congr_deriv
    change (U s) (Complex.I • H (X s - Y s)) +
      U s ((-Complex.I) • H (X s) - (-Complex.I) • P (H (Y s))) = _
    simp [g,map_sub,smul_sub,neg_smul]
    abel
  have hUcont : Continuous U := continuous_iff_continuousAt.mpr (fun s => (dU s).continuousAt)
  have hYcont : ContinuousOn Y (Set.uIcc 0 t) :=
    fun s hs => (hY s (subI hs)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Set.uIcc 0 t) := by
    unfold g
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hg.intervalIntegrable
  have hgNorm (s : ℝ) : ‖g s‖ = ‖H (Y s) - P (H (Y s))‖ := by
    rw [show g s = _ from rfl, hnorm, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hbound := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) ht.1
  rw [hint] at hbound
  simp_rw [hgNorm] at hbound
  have h0 : f 0 = X 0 - P (X 0) := by
    change exp ((0:ℝ) • A) (X 0 - Y 0) = _
    rw [zero_smul ℝ A, exp_zero, hinit]
    rfl
  have hfirst : ‖X t - Y t‖ ≤ ‖X 0 - P (X 0)‖ +
      ∫ s in (0:ℝ)..t, ‖H (Y s) - P (H (Y s))‖ := by
    calc
      _ = ‖f t‖ := (hnorm t _).symm
      _ = ‖f t - f 0 + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f t - f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ _ := by rw [←h0, add_comm ‖f 0‖]; exact add_le_add hbound le_rfl
  refine ⟨hfirst, ?_⟩
  calc
    _ = ‖(u t - R (X t)) + R (X t - Y t)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖u t - R (X t)‖ + ‖R (X t - Y t)‖ := norm_add_le _ _
    _ ≤ ε t + ‖R‖ * ‖X t - Y t‖ := add_le_add (hR t ht) (R.le_opNorm _)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hfirst (norm_nonneg R))
