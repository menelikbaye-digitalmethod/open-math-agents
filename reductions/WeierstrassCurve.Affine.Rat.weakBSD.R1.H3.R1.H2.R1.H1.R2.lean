import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1
-- Credit: @theopavlove
-- uses note #485508
-- uses note #484816

/-! Absolute convergence of the Hasse-Weil coefficients, together with rapid decay at zero of every
rational additive kernel, gives the entire strip-bounded continuation required by the parent
hypothesis. The Mellin identification on the half-plane of absolute convergence is the merged
kernel calculus; rapid decay upgrades it to an entire function and supplies the closed-strip bound.
The decay itself is the modularity input and is not proved here. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ) (p : ℝ),
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose
        (fun n : ℕ ↦ (E.LFunction n : ℂ)) (r : ℝ))
      (fun y : ℝ ↦ y ^ p)

section Bridge

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
open Set Filter MeasureTheory Asymptotics Complex
open scoped Topology Real

namespace StripBound

/-- Two integrable endpoint moments give a single bound for the whole closed strip. -/
theorem mellin_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) {a b : ℝ} (ha : MellinConvergent f (a : ℂ))
    (hb : MellinConvergent f (b : ℂ)) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let K (s : ℂ) (t : ℝ) := (t : ℂ) ^ (s - 1) • f t
  change IntegrableOn (K a) (Ioi 0) at ha
  change IntegrableOn (K b) (Ioi 0) at hb
  refine ⟨∫ t : ℝ in Ioi 0, (‖K a t‖ + ‖K b t‖), ?_⟩
  intro s hs₁ hs₂
  apply norm_integral_le_of_norm_le (ha.norm.add hb.norm)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  change 0 < t at ht
  change ‖K s t‖ ≤ ‖K a t‖ + ‖K b t‖
  simp only [K, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re]
  rcases le_total t 1 with ht₁ | ht₁
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (sub_le_sub_right hs₁ 1)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht₁ (sub_le_sub_right hs₂ 1)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))

end StripBound

open StripBound

lemma lfunction_zero (E : WeierstrassCurve.Affine ℚ) : (E.LFunction 0 : ℂ) = 0 := by
  simp [ArithmeticFunction.map_zero]

lemma norm_div_eq_norm_term {a : ℕ → ℂ} {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ‖a n‖ / (n : ℝ) ^ b = ‖LSeries.term a (b : ℂ) n‖ := by
  rw [LSeries.norm_term_eq]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Real.zero_rpow hb.ne']
  · simp [hn.ne']

lemma summable_norm_div_of_LSeriesSummable {a : ℕ → ℂ} {b : ℝ} (hb : 0 < b)
    (h : LSeriesSummable a (b : ℂ)) :
    Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ b := by
  have hEq : (fun n : ℕ ↦ ‖LSeries.term a (b : ℂ) n‖) =
      fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ b := by
    funext n
    exact (norm_div_eq_norm_term hb n).symm
  rw [← hEq]
  exact summable_norm_iff.mpr h

lemma twist_coeff (a : ℕ → ℂ) (r : ℝ) (n : ℕ) :
    additiveTwist_ex.choose a r n =
      a n * Complex.exp (2 * Real.pi * Complex.I * n * (r : ℂ)) := by
  rw [additiveTwist_ex.choose_spec]

lemma continuation_of_cusp_decay (a : ℕ → ℂ) (r : ℝ) (ha0 : a 0 = 0)
    (habs : ∀ b : ℝ, 3 / 2 < b → Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ b))
    (hzero : ∀ p : ℝ, additiveKernel_ex.choose a r =O[𝓝[>] 0] fun y : ℝ ↦ y ^ p) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = completedAdditiveL_ex.choose a r s := by
  let K := additiveKernel_ex.choose a r
  have hc : LocallyIntegrableOn K (Ioi 0) :=
    (continuousOn_additiveKernel (b := 7 / 4) ha0 (by norm_num) (by norm_num)
      (habs _ (by norm_num)) r).locallyIntegrableOn measurableSet_Ioi
  have ht : K =O[atTop] fun y : ℝ ↦ Real.exp (-(2 * Real.pi) * y) :=
    isBigO_additiveKernel_atTop (b := 7 / 4) ha0 (by norm_num) (by norm_num)
      (habs _ (by norm_num)) r
  have hM (s : ℂ) : MellinConvergent K s :=
    mellinConvergent_of_isBigO_rpow_exp (a := 2 * Real.pi) (b := s.re - 1) (by positivity)
      hc ht (hzero (-(s.re - 1))) (by linarith)
  refine ⟨mellin K, ?_, ?_, ?_⟩
  · intro s
    exact mellin_differentiableAt_of_isBigO_rpow_exp (a := 2 * Real.pi) (b := s.re - 1)
      (by positivity) hc ht (hzero (-(s.re - 1))) (by linarith)
  · obtain ⟨C, hC⟩ := mellin_strip K (a := 0) (b := 2) (hM _) (hM _)
    exact ⟨C, fun s hs ↦ hC s hs.1 hs.2⟩
  · intro s hs
    obtain ⟨b, hlow, hhigh⟩ := exists_between (lt_min hs (by norm_num : (3 / 2 : ℝ) < 2))
    have hbs : b < s.re := hhigh.trans_le (min_le_left _ _)
    have hb2 : b ≤ 2 := hhigh.le.trans (min_le_right _ _)
    exact mellin_additiveKernel ha0 (by linarith : 0 ≤ b) hb2 (habs b hlow) r hbs

end Bridge

open scoped Topology

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H1 := by
  intro hconv hdecay E hE
  refine ⟨@hconv E hE, fun r => ?_⟩
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have ha0 : a 0 = 0 := lfunction_zero E
  have habs : ∀ b : ℝ, 3 / 2 < b → Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ b := by
    intro b hb
    exact summable_norm_div_of_LSeriesSummable (by linarith)
      (@hconv E hE (b : ℂ) (by simpa using hb))
  have hzero : ∀ p : ℝ,
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose a (r : ℝ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun y : ℝ ↦ y ^ p := by
    intro p
    simpa [show a = fun n : ℕ ↦ (E.LFunction n : ℂ) from rfl] using @hdecay E hE r p
  obtain ⟨L, hL, hM, heq⟩ := continuation_of_cusp_decay a (r : ℝ) ha0 habs hzero
  refine ⟨L, hL, hM, fun s hs => ?_⟩
  rw [heq s hs,
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.completedAdditiveL_ex.choose_spec]
  congr 1
  refine LSeries_congr ?_ s
  intro n hn
  exact twist_coeff a (r : ℝ) n

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2
