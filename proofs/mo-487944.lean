import OMAStatements.S_mo_487944
import Mathlib

-- Proves the formula. Duhamel: FTC on exp((1-s)X) exp(sY) gives exp Y - exp X as an integral;
-- exp is analytic, so its Frechet derivative is the limit of slopes, a continuous parametric integral.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_487944

open OMA.S_mo_487944
open NormedSpace intervalIntegral Filter Topology

variable {Alg : Type*} [NormedRing Alg] [NormedAlgebra ℝ Alg] [CompleteSpace Alg]

lemma exp_cont : Continuous (exp : Alg → Alg) :=
  continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

lemma hasDerivAt_exp_one_sub (X : Alg) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((1 - u) • X)) (-(exp ((1 - s) • X) * X)) s := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (1 - s)
  have h3 := h2.scomp s h1
  simpa [Function.comp_def] using h3

/-- Duhamel: `exp Y - exp X` is the integral of `exp ((1 - s) X) (Y - X) exp (s Y)`. -/
lemma duhamel (X Y : Alg) :
    exp Y - exp X = ∫ s in (0:ℝ)..1, exp ((1 - s) • X) * (Y - X) * exp (s • Y) := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => exp ((1 - u) • X) * exp (u • Y))
        (exp ((1 - s) • X) * (Y - X) * exp (s • Y)) s := by
    intro s _
    have h := (hasDerivAt_exp_one_sub X s).fun_mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y s)
    convert h using 1
    noncomm_ring
  have hc : Continuous (exp : Alg → Alg) := exp_cont
  have hcont : Continuous (fun s : ℝ => exp ((1 - s) • X) * (Y - X) * exp (s • Y)) := by
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp

/-- The Frechet derivative of `exp` at `X` in the direction `V`. -/
lemma fderiv_exp_apply (X V : Alg) :
    fderiv ℝ exp X V = ∫ s in (0:ℝ)..1, exp ((1 - s) • X) * V * exp (s • X) := by
  have hd : DifferentiableAt ℝ (exp : Alg → Alg) X := (exp_analytic (𝕂 := ℝ) X).differentiableAt
  have hl : HasDerivAt (fun h : ℝ => X + h • V) V 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add X
  have hline : HasDerivAt (fun h : ℝ => exp (X + h • V)) (fderiv ℝ exp X V) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  set Phi : ℝ → Alg := fun h => ∫ s in (0:ℝ)..1, exp ((1 - s) • X) * V * exp (s • (X + h • V))
    with hPhi
  have hc : Continuous (exp : Alg → Alg) := exp_cont
  have hPhic : Continuous Phi := by
    apply continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hslope : ∀ h : ℝ, h ≠ 0 → slope (fun h : ℝ => exp (X + h • V)) 0 h = Phi h := by
    intro h hh
    rw [slope_def_module]
    simp only [zero_smul, add_zero, sub_zero]
    rw [duhamel X (X + h • V)]
    have : ∀ s : ℝ, exp ((1 - s) • X) * (X + h • V - X) * exp (s • (X + h • V)) =
        h • (exp ((1 - s) • X) * V * exp (s • (X + h • V))) := by
      intro s
      rw [add_sub_cancel_left, mul_smul_comm, smul_mul_assoc]
    simp_rw [this, intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rfl
  have t1 := hasDerivAt_iff_tendsto_slope.mp hline
  have t2 : Tendsto Phi (𝓝[≠] (0:ℝ)) (𝓝 (Phi 0)) :=
    (hPhic.tendsto 0).mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (slope (fun h : ℝ => exp (X + h • V)) 0) (𝓝[≠] (0:ℝ)) (𝓝 (Phi 0)) := by
    refine t2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hslope h hh).symm
  rw [tendsto_nhds_unique t1 t3, hPhi]
  simp

theorem solution : type_of% @OMA.S_mo_487944.main := by
  intro E _ _ _ A hA t
  have hd : DifferentiableAt ℝ (exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (A t) :=
    (exp_analytic (𝕂 := ℝ) (A t)).differentiableAt
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hA t).hasDerivAt
  rw [fderiv_exp_apply] at h
  exact h

end OMA.P_mo_487944

theorem OMA.solution : type_of% @OMA.S_mo_487944.main := OMA.P_mo_487944.solution
