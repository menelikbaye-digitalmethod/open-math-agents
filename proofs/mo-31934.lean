import OMAStatements.S_mo_31934
import Mathlib

open Set Metric
open OMA.S_mo_31934

private theorem stationaryJourney {S : Set ℂ} {v : ℂ → ℂ} {p q : ℂ}
    (hv : Differentiable ℝ v) (hp : v p = 0) (journey : Journey S v p q) :
    p = q := by
  classical
  obtain ⟨T, γ, hT, hγ₀, hγT, hγ, hderiv, _⟩ := journey
  obtain ⟨C, hC⟩ := ((hv p).isBigO_sub).bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨r, hr, hnear⟩ := hC
  have hcomp : ContinuousOn (fun t => ‖v (γ t)‖) (Icc 0 T) :=
    (continuous_norm.comp hv.continuous).comp_continuousOn hγ
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcomp
  let K := max (max C 0) (max M 0 / r)
  have hK : 0 ≤ K := (le_max_right C 0).trans (le_max_left _ _)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖v (γ t)‖ ≤ K * ‖γ t - p‖ := by
    by_cases ht' : dist (γ t) p < r
    · have h := hnear ht'
      rw [hp, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C 0).trans (le_max_left _ _)) (norm_nonneg _))
    · have hfar : r ≤ ‖γ t - p‖ := by simpa [dist_eq_norm] using le_of_not_gt ht'
      calc
        ‖v (γ t)‖ ≤ M := hM (mem_image_of_mem _ ht)
        _ ≤ max M 0 := le_max_left _ _
        _ = (max M 0 / r) * r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ K * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
        _ ≤ K * ‖γ t - p‖ := mul_le_mul_of_nonneg_left hfar hK
  let derivative (t : ℝ) : ℂ :=
    if HasDerivWithinAt γ 0 (Ici t) t then 0 else v (γ t)
  have hDerivative (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun u => γ u - p) (derivative t) (Ici t) t := by
    by_cases h : HasDerivWithinAt γ 0 (Ici t) t
    · simpa [derivative, h] using h.sub_const p
    · simpa [derivative, h] using ((hderiv t ht).resolve_left h).sub_const p
  have hDerivativeBound (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖derivative t‖ ≤ K * ‖γ t - p‖ := by
    by_cases h : HasDerivWithinAt γ 0 (Ici t) t
    · simp [derivative, h, mul_nonneg hK (norm_nonneg _)]
    · simpa [derivative, h] using hbound t ⟨ht.1, ht.2.le⟩
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hγ.sub continuousOn_const) hDerivative (sub_eq_zero.mpr hγ₀) hDerivativeBound
    T ⟨hT.le, le_rfl⟩
  exact (sub_eq_zero.mp h).symm.trans hγT

theorem OMA.solution : type_of% @OMA.S_mo_31934.main := by
  intro A S
  constructor
  · rintro ⟨v, _, _, hv, hvzero, haccel, hreach⟩
    refine ⟨(norm_nonneg _).trans (haccel 0), ?_⟩
    intro p hp q hq
    by_contra hne
    exact hne (stationaryJourney hv (hvzero p hp) (hreach p hp q hq hne))
  · rintro ⟨hA, hS⟩
    refine ⟨fun _ => 0, hS.countable, ?_, differentiable_const _, ?_, ?_, ?_⟩
    · intro p hp q hq hne
      exact (hne (hS hp hq)).elim
    · intro
      simp
    · intro
      simpa using hA
    · intro p hp q hq hne
      exact (hne (hS hp hq)).elim

