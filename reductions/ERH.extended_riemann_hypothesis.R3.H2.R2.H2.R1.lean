import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Any zero-free entire continuation of the germ passes every sufficiently fine
Taylor grid. The reduction separates the critical strip and the absolutely
convergent half-plane. The quantitative section estimate is from @deepqntm's
parent grid reduction. -/
namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1

open Complex Filter Metric Set
open scoped Topology

private theorem compact_grid_from_section_estimate
    (F : ℂ → ℂ) (P : ℕ → ℂ → ℂ) (hF : Continuous F)
    (q T : ℝ) (hzero : ∀ z : ℂ, q ≤ z.re → F z ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 2*T →
      ‖F z - P n z‖ ≤ C * (((2:ℝ)^n)^2)⁻¹) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, q ≤ z.re → |z.re| ≤ T → |z.im| ≤ T →
      ((2:ℝ)^n)⁻¹ ≤ ‖P n z‖ := by
  let B : Set ℂ := closedBall 0 (2*T) ∩ { z | q ≤ z.re }
  have hB : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) (2*T)).inter_right (isClosed_le continuous_const continuous_re)
  have hmem (z : ℂ) (hz : q ≤ z.re) (hr : |z.re| ≤ T) (hi : |z.im| ≤ T) : z ∈ B := by
    exact ⟨mem_closedBall_zero_iff.mpr
      ((norm_le_abs_re_add_abs_im z).trans (by linarith)), hz⟩
  rcases B.eq_empty_or_nonempty with hnil | hne
  · exact Filter.Eventually.of_forall fun n z hz hr hi => by
      have hh := hmem z hz hr hi
      rw [hnil] at hh
      exact hh.elim
  obtain ⟨z₀, hz₀, hmin⟩ := hB.exists_isMinOn hne hF.norm.continuousOn
  let δ := ‖F z₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hzero z₀ hz₀.2)
  have hε : 0 < δ/(1+C) := div_pos hδ (by linarith)
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simp only [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim' := hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hlim'] with n hn
  intro z hz hr hi
  let d := ((2:ℝ)^n)⁻¹
  change d ≤ _
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [inv_eq_one_div]
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hdc : d*(1+C) ≤ δ := (lt_div_iff₀ (by linarith)).mp hn |>.le
  have hsmall : C*d^2 ≤ C*d :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hd0 (sub_nonneg.2 hd1)]) hC
  have hzB := hmem z hz hr hi
  have he := hP n z (mem_closedBall_zero_iff.mp hzB.1)
  rw [← inv_pow] at he
  change ‖F z - P n z‖ ≤ C*d^2 at he
  have hnorm := norm_add_le (F z - P n z) (P n z)
  rw [sub_add_cancel] at hnorm
  have hlo : δ ≤ ‖F z‖ := hmin hzB
  linarith


open NumberField NumberField.InfinitePlace
open scoped NumberField

private noncomputable def completed (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  s*(s-1)*(Complex.exp (s*(Real.log (discr K).natAbs/2 : ℝ))*
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)*dedekindZeta K s

/-- An entire continuation of the completed germ that has no zeros in the
half-strip (1/2<\Re s≤1), including the regularized pole at one. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F =ᶠ[𝓝 (2 : ℂ)] completed K ∧
    ∀ z : ℂ, (1/2 : ℝ) < z.re → z.re ≤ 1 → F z ≠ 0

/-- Nonvanishing of the completed germ in the half-plane of absolute
convergence, expressed for an entire extension. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ),
  Differentiable ℂ F → F =ᶠ[𝓝 (2 : ℂ)] completed K →
    ∀ z : ℂ, 1 < z.re → F z ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2.H2 := by
  intro hstrip hright K _ _ G a q hq T L
  obtain ⟨F, hF, hgerm, hnonzero⟩ := hstrip K
  have hzero (z : ℂ) (hz : (q : ℝ) ≤ z.re) : F z ≠ 0 := by
    by_cases hz₁ : z.re ≤ 1
    · exact hnonzero z (hq.trans_le hz) hz₁
    · exact hright K F hF hgerm z (lt_of_not_ge hz₁)
  let P (n : ℕ) (z : ℂ) := ∑ l ∈ Finset.range (n+1), a l*(z-2)^l
  let R : ℝ := max 1 (2*(T : ℝ))
  obtain ⟨C, hC, hsec⟩ :=
    OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2.section_estimate F hF R
      (le_max_left _ _)
  have hderiv (l : ℕ) : iteratedDeriv l F 2 = iteratedDeriv l G 2 :=
    hgerm.iteratedDeriv_eq l
  have hP (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 2*(T : ℝ)) :
      ‖F z - P n z‖ ≤ C * (((2:ℝ)^n)^2)⁻¹ := by
    have hzR : ‖z‖ ≤ R := hz.trans (le_max_right _ _)
    simpa only [P, a, hderiv, sub_self, norm_zero, zero_add] using hsec n z z hzR hzR
  obtain ⟨N, hgrid⟩ := eventually_atTop.mp
    (compact_grid_from_section_estimate F P hF.continuous (q : ℝ) T hzero C hC hP)
  let n := max L N
  refine ⟨n, le_max_left _ _, ?_⟩
  intro j k D x y hx hTx hTy
  let z : ℂ := (x:ℂ) + (y:ℂ)*I
  have hr : z.re = x := by simp [z]
  have hi : z.im = y := by simp [z]
  exact hgrid n (le_max_right _ _) z (hr ▸ hx) (hr ▸ hTx) (hi ▸ hTy)

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1
