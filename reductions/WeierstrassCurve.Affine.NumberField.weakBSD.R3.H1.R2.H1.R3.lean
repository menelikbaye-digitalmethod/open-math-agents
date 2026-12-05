import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exponential-smoothing reduction for holomorphic continuation of the completed L-function

We approximate the Dirichlet series by finite exponentially damped partial sums,
each of which is entire. Pointwise convergence on the region of absolute convergence
(Re(s) > 3/2) is separated from locally uniform convergence on Re(s) > 1/2. By the
Weierstrass theorem for locally uniform limits of holomorphic functions and the
nonvanishing holomorphy of the archimedean Gamma factor on Re(s) > 0, the two inputs
yield the completed holomorphic continuation.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3

open Filter Set
open scoped Topology

private lemma gamma_nonzero {z : ℂ} (hz : 0 < z.«re») : Complex.Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (by simp [Real.«pi_ne_zero»]) (Complex.Gamma_ne_zero_of_re_pos hz)

private lemma gamma_analytic {z : ℂ} (hz : 0 < z.«re») : AnalyticAt ℂ Complex.Gammaℂ z := by
  have h := (Complex.differentiable_Gammaℂ_inv.analyticAt z).«inv» (inv_ne_zero (gamma_nonzero hz))
  change AnalyticAt ℂ (fun s ↦ ((Complex.Gammaℂ s)⁻¹)⁻¹) z at h
  simpa only [inv_inv] using h

private lemma smoothed_sum_differentiable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (n : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦
      ∑ m ∈ Finset.range n,
        Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m) := by
  refine Differentiable.«fun_sum» fun m _ ↦ ?_
  refine (differentiable_const _).«mul» ?_
  by_cases hm : m = 0
  · subst hm
    have hzero : (fun s : ℂ ↦ LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s 0) = fun _ ↦ 0 := by
      ext s
      simp [LSeries.term]
    rw [hzero]
    exact differentiable_const 0
  · have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hterm :
        (fun s : ℂ ↦ LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m) =
        fun s : ℂ ↦ (E.LFunction m : ℂ) / (m : ℂ) ^ s := by
      ext s
      simp [LSeries.term, hm]
    rw [hterm]
    refine (differentiable_const _).«div»
      (Differentiable.const_cpow differentiable_id (Or.inl hmC)) ?_
    intro s
    rw [Complex.cpow_def_of_ne_zero hmC]
    exact Complex.«exp_ne_zero» _

/-- On the half-plane of absolute convergence Re(s) > 3/2, the exponentially smoothed
partial sums converge pointwise to the Euler L-series of E over K. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.«re» →
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range n,
        Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
      Filter.«atTop» (nhds (E.LSeries s))

/-- On the extended half-plane Re(s) > 1/2, the exponentially smoothed partial sums
converge locally uniformly to a limit function G. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun n : ℕ ↦ fun s : ℂ ↦ ∑ m ∈ Finset.range n,
          Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        G Filter.«atTop» {s : ℂ | 1 / 2 < s.«re»}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨G, hG⟩ := h2 K E
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.«re»}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGdiff : DifferentiableOn ℂ G U :=
    hG.differentiableOn
      (Filter.Eventually.«of_forall» fun n ↦ (smoothed_sum_differentiable E n).differentiableOn) hU
  have hGana : AnalyticOnNhd ℂ G U := hGdiff.analyticOnNhd hU
  have hGeq : ∀ s : ℂ, 3 / 2 < s.«re» → G s = E.LSeries s := by
    intro s hs
    have hsU : s ∈ U := by
      change (1 : ℝ) / 2 < s.«re»
      linarith
    exact tendsto_nhds_unique (hG.tendsto_at hsU) (h1 K E s hs)
  refine ⟨fun s ↦ G s * (Complex.Gammaℂ s) ^ Module.finrank ℚ K, ?_, ?_⟩
  · intro s hs
    have hs0 : 0 < s.«re» := by
      change (1 : ℝ) / 2 < s.«re» at hs
      linarith
    exact (hGana s hs).«mul» ((gamma_analytic hs0).«pow» _)
  · intro s hs
    have hs0 : 0 < s.«re» := by linarith
    have hg : Complex.Gammaℂ s ≠ 0 := gamma_nonzero hs0
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hg, one_pow, mul_one]
    exact hGeq s hs

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3
