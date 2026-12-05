import OMAReductions.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1
import Mathlib

/-! # Beurling-Nyman dilation step H2 -/

namespace BNStepH2

open RiemannHypothesis MeasureTheory Set

noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)

noncomputable abbrev ind (s : Set ℝ) (hs : MeasurableSet s) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)

lemma ind_coe (s : Set ℝ) (hs : MeasurableSet s) :
    (ind s hs : ℝ → ℝ) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn

lemma coe_sum (n : ℕ) (c θ : Fin n → ℝ) :
    (fractScalarInvSumL2 n c θ : ℝ → ℝ) =ᵐ[μ] fun x => ∑ ν, c ν * Int.fract (θ ν / x) := by
  have hp : ∀ᵐ x ∂μ, ∀ i : Fin n,
      (c i • (fractScalarInv_memLp2 (θ i)).toLp (fractScalarInv (θ i))) x = c i * Int.fract (θ i / x) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Lp.coeFn_smul (c i) ((fractScalarInv_memLp2 (θ i)).toLp (fractScalarInv (θ i))),
      (fractScalarInv_memLp2 (θ i)).coeFn_toLp] with x hs ht
    simp [hs, ht, fractScalarInv]
  exact (Lp.coeFn_fun_finsetSum Finset.univ _).trans (hp.mono fun x hx => Finset.sum_congr rfl fun i _ => hx i)

lemma norm_sq_int (F : Lp ℝ 2 μ) (φ : ℝ → ℝ) (h : (F : ℝ → ℝ) =ᵐ[μ] φ) :
    ‖F‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, φ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]

lemma dil_sq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (c θ : Fin n → ℝ)
    (hθ : ∀ ν, θ ν ∈ Ioc (0 : ℝ) 1) (hsum : ∑ ν, c ν * θ ν = 0) :
    ‖fractScalarInvSumL2 n c (fun ν => a * θ ν) - ind (Iic a) measurableSet_Iic‖ ^ 2 =
      a * ‖fractScalarInvSumL2 n c θ - ind univ MeasurableSet.univ‖ ^ 2 := by
  let ψ (y : ℝ) := ∑ ν, c ν * Int.fract (θ ν / y) - 1
  let φ (x : ℝ) := ∑ ν, c ν * Int.fract (a * θ ν / x) - (Iic a).indicator (fun _ => (1 : ℝ)) x
  rw [norm_sq_int _ φ (by
      filter_upwards [Lp.coeFn_sub (fractScalarInvSumL2 n c (fun ν => a * θ ν)) (ind (Iic a) measurableSet_Iic),
        coe_sum n c (fun ν => a * θ ν), ind_coe (Iic a) measurableSet_Iic] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]),
    norm_sq_int _ ψ (by
      filter_upwards [Lp.coeFn_sub (fractScalarInvSumL2 n c θ) (ind univ MeasurableSet.univ),
        coe_sum n c θ, ind_coe univ MeasurableSet.univ] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, indicator_univ]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right ha1.le)
      (fun x ⟨⟨hx0, _⟩, hxa⟩ => by
        have hgt : a < x := lt_of_not_ge fun h => hxa ⟨hx0, h⟩
        have hfr (ν) : Int.fract (a * θ ν / x) = a * θ ν / x :=
          Int.fract_eq_self.mpr ⟨by have := (hθ ν).1; positivity,
            (div_lt_one hx0).mpr (by nlinarith [(hθ ν).1, (hθ ν).2])⟩
        have hs : ∑ ν, c ν * (a * θ ν / x) = a / x * ∑ ν, c ν * θ ν := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        show (∑ ν, c ν * Int.fract (a * θ ν / x) - (Iic a).indicator (fun _ => (1 : ℝ)) x) ^ 2 = 0
        rw [indicator_of_notMem (show x ∉ Iic a from not_le.mpr hgt), sub_zero]
        simp only [hfr]; rw [hs, hsum]; ring),
    setIntegral_congr_fun measurableSet_Ioc (fun x hx => by
      show (∑ ν, c ν * Int.fract (a * θ ν / x) - (Iic a).indicator (fun _ => (1 : ℝ)) x) ^ 2 =
        (∑ ν, c ν * Int.fract (θ ν / (x / a)) - 1) ^ 2
      rw [indicator_of_mem (Set.mem_Iic.mpr hx.2)]
      have hfr (ν) : Int.fract (a * θ ν / x) = Int.fract (θ ν / (x / a)) := by
        rw [div_div_eq_mul_div]; ring_nf
      simp only [hfr]),
    ← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_div (fun y => ψ y ^ 2) ha0.ne', zero_div, div_self ha0.ne', smul_eq_mul]

end BNStepH2
open RiemannHypothesis MeasureTheory Set BNStepH2 in
theorem OMA.solution : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1.H2 := by
  unfold OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1.H2
  dsimp only
  intro hone a
  have hae : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  rcases le_or_gt a 0 with ha0 | ha0
  · have hz : ind (Iic a) measurableSet_Iic = 0 := Lp.ext (by
      filter_upwards [ind_coe (Iic a) measurableSet_Iic, Lp.coeFn_zero ℝ 2 μ, hae] with x h1 h2 hx
      rw [h1, h2, indicator_of_notMem (show x ∉ Iic a from not_le.mpr (ha0.trans_lt hx.1))]; rfl)
    change ind (Iic a) measurableSet_Iic ∈ _
    rw [hz]
    exact subset_closure ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, by simp [fractScalarInvSumL2]⟩
  rcases le_or_gt 1 a with ha1 | ha1
  · have he : ind (Iic a) measurableSet_Iic = ind univ MeasurableSet.univ := Lp.ext (by
      filter_upwards [ind_coe (Iic a) measurableSet_Iic, ind_coe univ MeasurableSet.univ, hae] with x h1 h2 hx
      rw [h1, h2, indicator_of_mem (Set.mem_Iic.mpr (hx.2.trans ha1)), indicator_univ])
    change ind (Iic a) measurableSet_Iic ∈ _
    rw [he]; exact hone
  rw [Metric.mem_closure_iff] at hone ⊢
  intro ε hε
  obtain ⟨_, ⟨n, c, θ, hθ, hsum, rfl⟩, hb⟩ := hone ε hε
  refine ⟨_, ⟨n, c, fun ν => a * θ ν, fun ν => ⟨mul_pos ha0 (hθ ν).1, by nlinarith [(hθ ν).1, (hθ ν).2]⟩,
    by rw [show (∑ ν, c ν * (a * θ ν)) = a * ∑ ν, c ν * θ ν by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hsum, mul_zero], rfl⟩, ?_⟩
  have key := dil_sq a ha0 ha1 n c θ hθ hsum
  rw [dist_eq_norm, norm_sub_rev] at hb ⊢
  set X := ‖fractScalarInvSumL2 n c (fun ν => a * θ ν) - ind (Iic a) measurableSet_Iic‖
  set Y := ‖fractScalarInvSumL2 n c θ - ind univ MeasurableSet.univ‖
  by_contra! hcon
  nlinarith [norm_nonneg (fractScalarInvSumL2 n c (fun ν => a * θ ν) - ind (Iic a) measurableSet_Iic),
    norm_nonneg (fractScalarInvSumL2 n c θ - ind univ MeasurableSet.univ),
    mul_le_mul hcon hcon hε.le (norm_nonneg _), mul_lt_mul'' hb hb (norm_nonneg _) (norm_nonneg _)]
