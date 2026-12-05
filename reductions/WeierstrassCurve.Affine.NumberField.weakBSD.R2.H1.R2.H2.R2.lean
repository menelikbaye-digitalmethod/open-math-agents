import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2
-- Credit: @LiJiaHua1024

/-!
Splits the small-argument theta expansion over number fields into:
- H1: the degree-one case ([K : ℚ] = 1), where the integral kernel collapses to exp(-t)
      and the classical exponential theta series decays faster than every real power near 0+.
- H2: the higher-degree case (2 ≤ [K : ℚ]), asking for a finite polar correction (without
      indicator cutoffs) whose remainder satisfies a single stretched-exponential bound
      exp(-c * x^(-α)) near 0+.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2

open Complex Set MeasureTheory Asymptotics Filter
open scoped Topology

/-- Degree-one case: the classical exponential theta series decays faster than every power near 0+. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∀ r : ℝ, (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.«exp» (-(n * x)) : ℂ))
      =O[𝓝[>] 0] (fun x ↦ x ^ r)

/-- Higher-degree case: finite power correction with a stretched-exponential remainder near 0+. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

lemma kernel_degree_one {d : ℕ} (hd : d = 1) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))) = Real.«exp» (-t) := by
  subst hd
  change (∫ u : Fin 0 → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))) = Real.«exp» (-t)
  have hm : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 :=
    Measure.«pi_empty_univ» (fun _ : Fin 0 ↦ (volume : Measure ℝ))
  simp [Measure.«real», hm]

lemma exp_neg_rpow_isBigO_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (r : ℝ) :
    (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α))) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have hT : Tendsto (fun x : ℝ ↦ x ^ (-α)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hpow : Tendsto (fun y : ℝ ↦ y ^ α) atTop atTop := tendsto_rpow_atTop hα
    have hcomp := hpow.comp hinv
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (x⁻¹) ^ α = x ^ (-α)
    rw [Real.«inv_rpow» (le_of_lt hx), Real.rpow_neg (le_of_lt hx)]
  have hAtTop : (fun y : ℝ ↦ Real.«exp» (-c * y)) =O[atTop] (fun y : ℝ ↦ y ^ (-r / α)) :=
    (isLittleO_exp_neg_mul_rpow_atTop hc (-r / α)).«isBigO»
  have hComp := hAtTop.comp_tendsto hT
  refine hComp.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change (x ^ (-α)) ^ (-r / α) = x ^ r
  rw [← Real.rpow_mul (le_of_lt hx)]
  congr 1
  field_simp [hα.ne']

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.«lt_or_eq_of_le» hpos with hd2 | hd1
  · obtain ⟨k, b, a, c, α, ha, hc, hα, hO⟩ := h2 K E hd2
    refine ⟨k, b, a, ha, fun r ↦ ?_⟩
    have hbig : (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α))) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) :=
      exp_neg_rpow_isBigO_rpow hc hα r
    have htrans := hO.trans hbig
    refine htrans.congr' ?_ EventuallyEq.rfl
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with x hx
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.«le»⟩
    simp only [Pi.«sub_apply», Finset.«sum_apply», Pi.smul_apply, smul_eq_mul,
      Set.indicator_of_mem hxIoc]
  · have hd1' : Module.finrank ℚ K = 1 := hd1.symm
    refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun r ↦ ?_⟩
    have hdeg1 := h1 K E hd1' r
    refine hdeg1.congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    simp only [Finset.univ_eq_empty, Finset.«sum_empty», sub_zero, Pi.«sub_apply», Pi.«zero_apply»]
    congr 1
    ext n
    rw [kernel_degree_one hd1']

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2
