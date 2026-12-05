import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! The conductor-normalized functional equation holds as a germ at the centre.
It permits checking only half of the finite Dirichlet sums: a first nonzero
central derivative automatically has the parity allowed by the sign. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1

open Filter
open scoped BigOperators Topology

/-- Entire continuation and local completed reflection with its actual conductor and sign. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (F : ℂ → ℂ) (N e : ℕ), HasseWeil.HasAnalyticContinuation E F ∧ 0 < N ∧ e < 2 ∧
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 ∧
      let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
      (fun z ↦ B (2-z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ)^e * B z

/-- Only the parity allowed by the sign needs an arithmetic cancellation estimate. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ) (N e : ℕ),
    HasseWeil.HasAnalyticContinuation E F → 0 < N → e < 2 →
    let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
    ((fun z ↦ B (2-z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ)^e * B z) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, j % 2 = e → Tendsto (T j) atTop (𝓝 0)

lemma gammaUnit (N : ℕ) :
    let u : ℂ → ℂ := fun z ↦ Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2)
    AnalyticAt ℂ u 1 ∧ u 1 ≠ 0 := by
  intro u
  have hΓ : AnalyticAt ℂ Complex.Gamma 1 := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
    · intro z hz
      refine (Complex.differentiableAt_Gamma z (fun m h ↦ ?_)).differentiableWithinAt
      have h' := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at h'
      have hm : (0 : ℝ) ≤ m := by positivity
      change 0 < z.re at hz
      linarith
    · exact (Complex.isOpen_re_gt 0).mem_nhds (by norm_num)
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (2 * Real.pi : ℂ) ^ (-z)) 1 := by
    have hn : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp only [Complex.cpow_def_of_ne_zero hn]
    fun_prop
  have hG : AnalyticAt ℂ Complex.Gammaℂ 1 := (analyticAt_const.mul hpow).mul hΓ
  refine ⟨?_, ?_⟩
  · exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (z/2))) 1).mul
      (hG.div analyticAt_const (by norm_num))
  · simp [u, Complex.exp_ne_zero, Complex.Gammaℂ_one, Real.pi_ne_zero]

private lemma allowed_parity {F u : ℂ → ℂ} {a e : ℕ} (he : e < 2)
    (hF : AnalyticAt ℂ F 1) (hu : AnalyticAt ℂ u 1) (hu0 : u 1 ≠ 0)
    (ho : analyticOrderAt F 1 = a)
    (hreflect : (fun z ↦ (u * F) (2-z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ)^e * (u * F) z) :
    a % 2 = e := by
  have ho' : analyticOrderAt (u * F) 1 = a := by
    rw [analyticOrderAt_mul hu hF, hu.analyticOrderAt_eq_zero.mpr hu0, zero_add, ho]
  have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hu.mul hF)).mp ho').2
  have hh := hreflect.iteratedDeriv_eq a
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at hh
  have hs : (-1 : ℂ)^a = (-1 : ℂ)^e := by
    apply mul_right_cancel₀ hn
    simpa only [smul_eq_mul, show (2:ℂ)-1 = 1 by norm_num] using hh
  have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [neg_one_pow_eq_pow_mod_two a] at hs
  interval_cases (a%2) <;> interval_cases e <;> norm_num at hs <;> rfl

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H2 := by
  intro h1 h2 E _ a T hstart j hj
  obtain ⟨F, N, e, hF, hN, he, hs, hFE⟩ := h1 E
  have hdiff : Differentiable ℂ F := fun z ↦ (hF.1 z).differentiableAt
  have hagree : F =ᶠ[𝓝 4] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds (by norm_num : (3/2 : ℝ) < (4 : ℂ).re)] with z hz
    exact hF.2 z hz
  have hlim (k : ℕ) : Tendsto (T k) atTop (𝓝 (iteratedDeriv k F 1)) :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.central_derivative_diagonal hdiff hagree hs k
  have hz : iteratedDeriv j F 1 = 0 := by
    by_cases ht : analyticOrderAt F 1 = ⊤
    · have hlocal : F =ᶠ[𝓝 (1:ℂ)] (fun _ : ℂ ↦ (0 : ℂ)) := analyticOrderAt_eq_top.mp ht
      simpa using hlocal.iteratedDeriv_eq j
    · let k := analyticOrderNatAt F 1
      have hk : analyticOrderAt F 1 = k := (Nat.cast_analyticOrderNatAt ht).symm
      obtain ⟨hlow, hneq⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF.1 1)).mp hk
      apply hlow j
      by_contra! hj'
      obtain ⟨hu, hu0⟩ := gammaUnit N
      have hpar := allowed_parity he (hF.1 1) hu hu0 hk hFE
      have hcancel := h2 E F N e hF hN he hFE hstart k (hj'.trans_lt hj) hpar
      exact hneq (tendsto_nhds_unique (hlim k) hcancel)
  simpa only [hz] using hlim j

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1
