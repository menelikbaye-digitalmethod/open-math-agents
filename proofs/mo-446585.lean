import OMAStatements.S_mo_446585
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace OMAProof_mo_446585

open MeasureTheory Set Filter Topology OMA.S_mo_446585
open scoped ENNReal

/-! ### Section 1: Elementary real inequalities and Lagrange multiplier bound -/

private lemma two_mul_log_le_sub_inv {u : ℝ} (hu : 1 ≤ u) :
    2 * Real.log u ≤ u - u⁻¹ := by
  let f : ℝ → ℝ := fun t => t - t⁻¹ - 2 * Real.log t
  have hcont : ContinuousOn f (Ici 1) :=
    (continuousOn_id.sub (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le zero_lt_one (mem_Ici.mp ht)).ne')).sub
      ((Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_one (mem_Ici.mp ht)).ne').const_mul 2)
  have hderiv : ∀ t ∈ interior (Ici (1 : ℝ)), HasDerivAt f ((1 - t⁻¹) ^ 2) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne'
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h3 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul 2
    have h4 : HasDerivAt f (1 - -(t ^ 2)⁻¹ - 2 * t⁻¹) t := (h1.fun_sub h2).fun_sub h3
    convert h4 using 1
    field_simp [ht0]
    ring
  have hmono : MonotoneOn f (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t ht).deriv]; exact sq_nonneg _)
  have h0 : f 1 ≤ f u := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp only [f, inv_one, sub_self, Real.log_one, mul_zero] at h0
  linarith

private lemma log_le_sqrt_sub_inv_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ Real.sqrt x - (Real.sqrt x)⁻¹ := by
  have hu : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have h1 := two_mul_log_le_sub_inv hu
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hnonneg : 0 ≤ x := by linarith
    conv_lhs => rw [← Real.sq_sqrt hnonneg]
    rw [Real.log_pow]
    ring
  linarith

private lemma two_mul_div_add_le_log {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hpos1 : ∀ t ∈ Ici (0 : ℝ), 0 < 1 + t := fun t ht => by linarith [mem_Ici.mp ht]
  have hpos2 : ∀ t ∈ Ici (0 : ℝ), 0 < 2 + t := fun t ht => by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn f (Ici 0) :=
    (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        (fun t ht => (hpos1 t ht).ne')).sub
      ((continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
        (fun t ht => (hpos2 t ht).ne'))
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have h1p : 0 < 1 + t := by linarith
    have h2p : 0 < 2 + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
      have h := (Real.hasDerivAt_log h1p.ne').comp t ((hasDerivAt_id t).const_add (1 : ℝ))
      simpa [Function.comp_def] using h
    have hd2 : HasDerivAt (fun x : ℝ => 2 * x / (2 + x)) (4 / (2 + t) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add (2 : ℝ)
      have hdiv := hnum.fun_div hden h2p.ne'
      refine hdiv.congr_deriv ?_
      field_simp [h2p.ne']
      ring
    have hsub := hd1.fun_sub hd2
    refine hsub.congr_deriv ?_
    field_simp [h1p.ne', h2p.ne']
    ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t ht).deriv]
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        positivity)
  have h0 : f 0 ≤ f u := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_self] at h0
  linarith

private lemma v1_at_one_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) :
    0 ≤ 2 * Real.log b + (1 - b ^ 2) / (b * (1 + a)) - Real.log ((1 + a * b) / (1 + a / b)) := by
  have hMp_pos : 0 < 1 + a / b := by positivity
  have hMq_pos : 0 < 1 + a * b := by positivity
  have hden_pos : 0 < b ^ 2 + a * b := by positivity
  have hx_ge : 1 ≤ (1 + a * b) / (b ^ 2 + a * b) := by
    rw [one_le_div hden_pos]
    nlinarith
  have hlog_eq : 2 * Real.log b - Real.log ((1 + a * b) / (1 + a / b)) =
      -Real.log ((1 + a * b) / (b ^ 2 + a * b)) := by
    rw [Real.log_div hMq_pos.ne' hMp_pos.ne', Real.log_div hMq_pos.ne' hden_pos.ne']
    have hb2 : b ^ 2 + a * b = b ^ 2 * (1 + a / b) := by field_simp [hb.ne']
    rw [hb2, Real.log_mul (pow_ne_zero 2 hb.ne') hMp_pos.ne', Real.log_pow]
    ring
  rw [show 2 * Real.log b + (1 - b ^ 2) / (b * (1 + a)) - Real.log ((1 + a * b) / (1 + a / b)) =
      (1 - b ^ 2) / (b * (1 + a)) - Real.log ((1 + a * b) / (b ^ 2 + a * b)) by linarith]
  have hsqrt := log_le_sqrt_sub_inv_sqrt hx_ge
  have hsimp : Real.sqrt ((1 + a * b) / (b ^ 2 + a * b)) -
      (Real.sqrt ((1 + a * b) / (b ^ 2 + a * b)))⁻¹ =
      (1 - b ^ 2) / Real.sqrt ((1 + a * b) * (b ^ 2 + a * b)) := by
    have hsq_prod : Real.sqrt ((1 + a * b) / (b ^ 2 + a * b)) =
        Real.sqrt (1 + a * b) / Real.sqrt (b ^ 2 + a * b) :=
      Real.sqrt_div hMq_pos.le _
    have hsq_mul : Real.sqrt ((1 + a * b) * (b ^ 2 + a * b)) =
        Real.sqrt (1 + a * b) * Real.sqrt (b ^ 2 + a * b) :=
      Real.sqrt_mul hMq_pos.le _
    rw [hsq_prod, hsq_mul, inv_div]
    have hs1 : Real.sqrt (1 + a * b) ≠ 0 := (Real.sqrt_pos.mpr hMq_pos).ne'
    have hs2 : Real.sqrt (b ^ 2 + a * b) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have h1 : Real.sqrt (1 + a * b) / Real.sqrt (b ^ 2 + a * b) -
        Real.sqrt (b ^ 2 + a * b) / Real.sqrt (1 + a * b) =
        ((Real.sqrt (1 + a * b)) ^ 2 - (Real.sqrt (b ^ 2 + a * b)) ^ 2) /
          (Real.sqrt (1 + a * b) * Real.sqrt (b ^ 2 + a * b)) := by
      field_simp [hs1, hs2]
    rw [h1, Real.sq_sqrt hMq_pos.le, Real.sq_sqrt hden_pos.le]
    congr 1
    ring
  rw [hsimp] at hsqrt
  have hgm : b * (1 + a) ≤ Real.sqrt ((1 + a * b) * (b ^ 2 + a * b)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : (1 + a * b) * (b ^ 2 + a * b) - (b * (1 + a)) ^ 2 = a * b * (1 - b) ^ 2 := by ring
    nlinarith [sq_nonneg (1 - b), mul_nonneg ha hb.le]
  have hdiv : (1 - b ^ 2) / Real.sqrt ((1 + a * b) * (b ^ 2 + a * b)) ≤
      (1 - b ^ 2) / (b * (1 + a)) :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) hgm
  linarith

private lemma v1_nonneg {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hr : 1 / (1 + a / b) ≤ r) :
    Real.log ((1 + a * b) / (1 + a / b)) + (1 / (b * (1 + a))) * (b ^ 2 / r - 1) +
      (b / (1 + a)) * (r - 1) ≤ 2 * Real.log b + (r - 1) * Real.log r := by
  have hMp_pos : 0 < 1 + a / b := by positivity
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  let μ : ℝ := b / (1 + a)
  have hμ_pos : 0 < μ := by positivity
  have hμ_le : μ ≤ 1 := by
    simp only [μ]
    rw [div_le_one (by positivity : (0 : ℝ) < 1 + a)]
    linarith
  let φ : ℝ → ℝ := fun x =>
    2 * Real.log b + (x - 1) * Real.log x - (1 / (b * (1 + a))) * (b ^ 2 / x - 1) -
      μ * (x - 1) - Real.log ((1 + a * b) / (1 + a / b))
  have hφ_cont : ContinuousOn φ (Ioi 0) := by
    have h1 : ContinuousOn (fun x : ℝ => (x - 1) * Real.log x) (Ioi 0) :=
      (continuousOn_id.sub continuousOn_const).mul
        (Real.continuousOn_log.mono fun x hx => (mem_Ioi.mp hx).ne')
    have h2 : ContinuousOn (fun x : ℝ => (1 / (b * (1 + a))) * (b ^ 2 / x - 1)) (Ioi 0) :=
      continuousOn_const.mul ((continuousOn_const.div continuousOn_id
        fun x hx => (mem_Ioi.mp hx).ne').sub continuousOn_const)
    have h3 : ContinuousOn (fun x : ℝ => μ * (x - 1)) (Ioi 0) :=
      continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    exact (((continuousOn_const.add h1).sub h2).sub h3).sub continuousOn_const
  have hφ_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt φ (Real.log x + 1 - x⁻¹ + μ * (x⁻¹ ^ 2 - 1)) x := by
    intro x hx
    have hd1 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log t) (1 * Real.log x + (x - 1) * x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).fun_mul (Real.hasDerivAt_log hx.ne')
    have hd2 : HasDerivAt (fun t : ℝ => (1 / (b * (1 + a))) * (b ^ 2 / t - 1))
        ((1 / (b * (1 + a))) * ((0 * x - b ^ 2 * 1) / x ^ 2)) x := by
      have hdiv := (hasDerivAt_const x (b ^ 2)).fun_div (hasDerivAt_id x) hx.ne'
      exact (hdiv.sub_const 1).const_mul _
    have hd3 : HasDerivAt (fun t : ℝ => μ * (t - 1)) (μ * 1) x :=
      ((hasDerivAt_id x).sub_const 1).const_mul μ
    have htot := ((((hasDerivAt_const x (2 * Real.log b)).fun_add hd1).fun_sub hd2).fun_sub hd3).sub_const
      (Real.log ((1 + a * b) / (1 + a / b)))
    refine htot.congr_deriv ?_
    simp only [μ]
    field_simp [hx.ne', hb.ne', (show (1 : ℝ) + a ≠ 0 by positivity)]
    ring
  have hφ1 : 0 ≤ φ 1 := by
    have h := v1_at_one_nonneg ha hb hb1
    have hEq : φ 1 = 2 * Real.log b + (1 - b ^ 2) / (b * (1 + a)) -
        Real.log ((1 + a * b) / (1 + a / b)) := by
      simp only [φ, sub_self, zero_mul, add_zero, div_one, mul_zero, sub_zero]
      ring
    linarith
  have hφ_ge : φ 1 ≤ φ r := by
    rcases le_total 1 r with hge1 | hle1
    · have hmono : MonotoneOn φ (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (hφ_cont.mono fun x hx => lt_of_lt_of_le zero_lt_one (mem_Ici.mp hx))
          (fun x hx => by
            rw [interior_Ici] at hx
            exact (hφ_deriv x (lt_trans zero_lt_one (mem_Ioi.mp hx))).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [interior_Ici] at hx
        have hx1 : 1 < x := mem_Ioi.mp hx
        have hxpos : 0 < x := lt_trans zero_lt_one hx1
        rw [(hφ_deriv x hxpos).deriv]
        have hlog : 1 - x⁻¹ ≤ Real.log x := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
          rw [Real.log_inv] at this
          linarith
        have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1.le
        have hinv_nonneg : 0 ≤ x⁻¹ := inv_nonneg.mpr hxpos.le
        have hfac : 0 ≤ 1 - x⁻¹ := by linarith
        have h2 : 0 ≤ 2 - μ * (1 + x⁻¹) := by nlinarith
        have hid : 2 * (1 - x⁻¹) + μ * (x⁻¹ ^ 2 - 1) = (1 - x⁻¹) * (2 - μ * (1 + x⁻¹)) := by ring
        nlinarith
      exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge1) hge1
    · have hanti : AntitoneOn φ (Icc (1 / (1 + a / b)) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hφ_cont.mono fun x hx => lt_of_lt_of_le (by positivity) hx.1)
          (fun x hx => (hφ_deriv x (lt_of_lt_of_le (by positivity) (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hxmem := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxmem.1
        rw [(hφ_deriv x hxpos).deriv]
        let t : ℝ := x⁻¹
        have ht1 : 1 ≤ t := (one_le_inv₀ hxpos).mpr hxmem.2
        have htMp : t ≤ 1 + a / b := by
          simp only [t]
          rw [inv_le_comm₀ hxpos hMp_pos]
          simpa [one_div] using hxmem.1
        let g : ℝ → ℝ := fun s => -Real.log s - (s - 1) + μ * (s ^ 2 - 1)
        have hEq : Real.log x + 1 - x⁻¹ + μ * (x⁻¹ ^ 2 - 1) = g t := by
          simp only [g, t, Real.log_inv]
          ring
        rw [hEq]
        have hg_conv : ConvexOn ℝ (Ioi (0 : ℝ)) g := by
          have hc1 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s => -Real.log s) :=
            strictConcaveOn_log_Ioi.concaveOn.neg
          have hc2 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => -(s - 1)) := by
            refine ⟨convex_Ioi 0, fun x _ y _ c d _ _ hcd => ?_⟩
            simp only [smul_eq_mul]
            nlinarith
          have hc3 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => μ * (s ^ 2 - 1)) := by
            have hsq : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => s ^ 2) :=
              (convexOn_pow 2).subset (fun s hs => (mem_Ioi.mp hs).le) (convex_Ioi 0)
            have h := (hsq.add (convexOn_const (-1 : ℝ) (convex_Ioi (0 : ℝ)))).smul hμ_pos.le
            exact h.congr (fun s _ => by change μ * (s ^ 2 + -1) = μ * (s ^ 2 - 1); ring)
          exact ((hc1.add hc2).add hc3).congr (fun s _ => by simp [g]; ring)
        have hg1 : g 1 = 0 := by simp [g]
        have hgMp : g (1 + a / b) ≤ 0 := by
          let u : ℝ := a / b
          have hu : 0 ≤ u := by positivity
          have ha_eq : a = b * u := by simp only [u]; field_simp [hb.ne']
          have hg_eq : g (1 + u) = -Real.log (1 + u) + u * (2 * b - 1) / (1 + b * u) := by
            simp only [g, μ, ha_eq]
            have hden : 1 + b * u ≠ 0 := by positivity
            field_simp [hden]
            ring
          change g (1 + u) ≤ 0
          rw [hg_eq]
          by_cases hb2 : 2 * b - 1 ≤ 0
          · have h1 : u * (2 * b - 1) / (1 + b * u) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu hb2) (by positivity)
            have h2 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
            linarith
          · push Not at hb2
            have hlog_lb := two_mul_div_add_le_log hu
            have hrat : u * (2 * b - 1) / (1 + b * u) ≤ 2 * u / (2 + u) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
        rcases eq_or_lt_of_le (show (1 : ℝ) ≤ 1 + a / b by linarith [div_nonneg ha hb.le]) with hMp1 | hMp1
        · have ht_eq : t = 1 := le_antisymm (hMp1 ▸ htMp) ht1
          rw [ht_eq, hg1]
        · have hden : 0 < (1 + a / b) - 1 := by linarith
          let θ : ℝ := (t - 1) / ((1 + a / b) - 1)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
          have hθ1 : 0 ≤ 1 - θ := by
            simp only [θ, sub_nonneg, div_le_one hden]
            linarith
          have hcomb : (1 - θ) • (1 : ℝ) + θ • (1 + a / b) = t := by
            have hmul : θ * ((1 + a / b) - 1) = t - 1 := div_mul_cancel₀ _ hden.ne'
            simp only [smul_eq_mul]
            linarith
          have hcv := hg_conv.2 (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
            (mem_Ioi.mpr hMp_pos) hθ1 hθ0 (by ring)
          rw [hcomb, hg1] at hcv
          simp only [smul_eq_mul, mul_zero, zero_add] at hcv
          exact hcv.trans (mul_nonpos_of_nonneg_of_nonpos hθ0 hgMp)
      exact hanti ⟨hr, hle1⟩ ⟨by rw [div_le_one hMp_pos]; linarith [div_nonneg ha hb.le], le_rfl⟩ hle1
  linarith [hφ1, hφ_ge]

private lemma exp_sub_linear_aux {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 - x - (1 - x) * Real.exp x - Real.exp (-x) := by
  let F : ℝ → ℝ := fun t => 2 - t - (1 - t) * Real.exp t - Real.exp (-t)
  have hcont : ContinuousOn F (Ici 0) :=
    (((continuous_const.sub continuous_id).sub ((continuous_const.sub continuous_id).mul Real.continuous_exp)).sub
      (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hderiv : ∀ t : ℝ, HasDerivAt F (t * Real.exp t + Real.exp (-t) - 1) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := (hasDerivAt_id t).const_sub (2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s) * Real.exp s)
        ((-1) * Real.exp t + (1 - t) * Real.exp t) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).fun_mul (Real.hasDerivAt_exp t)
    have hd3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h
    have htot := (hd1.fun_sub hd2).fun_sub hd3
    exact htot.congr_deriv (by ring)
  have hmono : MonotoneOn F (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        rw [(hderiv t).deriv]
        have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht_pos.le
        have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        nlinarith)
  have h0 : F 0 ≤ F x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [F, sub_zero, neg_zero, Real.exp_zero, mul_one] at h0
  linarith

private lemma v2_nonneg {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hr : 1 / (1 + a / b) ≤ r) :
    Real.log ((1 + a * b) / (1 + a / b)) + (1 / (b * (1 + a))) * (1 + a * b - 1) +
      (b / (1 + a)) * (r - 1) ≤ Real.log (1 + a * b) + r * Real.log r := by
  have hMp_pos : 0 < 1 + a / b := by positivity
  have hMq_pos : 0 < 1 + a * b := by positivity
  let μ : ℝ := b / (1 + a)
  let r₀ : ℝ := max (1 / (1 + a / b)) (Real.exp (μ - 1))
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let h : ℝ → ℝ := fun x => x * Real.log x - μ * (x - 1)
  have hh_cont : ContinuousOn h (Ioi 0) :=
    (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => (mem_Ioi.mp hx).ne')).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hh_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h (Real.log x + 1 - μ) x := by
    intro x hx
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx.ne')
    have hd2 : HasDerivAt (fun t : ℝ => μ * (t - 1)) (μ * 1) x :=
      ((hasDerivAt_id x).sub_const 1).const_mul μ
    exact (hd1.fun_sub hd2).congr_deriv (by rw [one_mul, mul_inv_cancel₀ hx.ne', mul_one])
  have hh_min : h r₀ ≤ h r := by
    rcases le_total r₀ r with hge | hle
    · have hmono : MonotoneOn h (Ici r₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici r₀)
          (hh_cont.mono fun x hx => lt_of_lt_of_le hr₀_pos (mem_Ici.mp hx))
          (fun x hx => by
            rw [interior_Ici] at hx
            exact (hh_deriv x (lt_trans hr₀_pos (mem_Ioi.mp hx))).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [interior_Ici] at hx
        have hxr₀ : r₀ < x := mem_Ioi.mp hx
        rw [(hh_deriv x (lt_trans hr₀_pos hxr₀)).deriv]
        have hle_exp : Real.exp (μ - 1) ≤ x := (le_max_right _ _).trans hxr₀.le
        have := Real.log_le_log (Real.exp_pos _) hle_exp
        rw [Real.log_exp] at this
        linarith
      exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge
    · have hanti : AntitoneOn h (Icc (1 / (1 + a / b)) r₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hh_cont.mono fun x hx => lt_of_lt_of_le (by positivity) hx.1)
          (fun x hx => (hh_deriv x (lt_of_lt_of_le (by positivity) (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        have hxmem := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxmem.1
        rw [(hh_deriv x hxpos).deriv]
        have hr₀_eq : r₀ = Real.exp (μ - 1) := by
          rcases le_total (1 / (1 + a / b)) (Real.exp (μ - 1)) with h1 | h2
          · exact max_eq_right h1
          · have : 1 / (1 + a / b) = r₀ := (max_eq_left h2).symm
            rw [interior_Icc] at hx
            linarith [hx.1, hx.2]
        have hxle : x ≤ Real.exp (μ - 1) := hr₀_eq ▸ hxmem.2
        have := Real.log_le_log hxpos hxle
        rw [Real.log_exp] at this
        linarith
      exact hanti ⟨hr, hle⟩ ⟨le_max_left _ _, le_rfl⟩ hle
  have hlog_split : Real.log (1 + a * b) - Real.log ((1 + a * b) / (1 + a / b)) =
      Real.log (1 + a / b) := by
    rw [Real.log_div hMq_pos.ne' hMp_pos.ne']
    ring
  have hlam_term : (1 / (b * (1 + a))) * (1 + a * b - 1) = a / (1 + a) := by
    have : 1 + a ≠ 0 := by positivity
    field_simp [hb.ne', this]
    ring
  suffices hgoal : 0 ≤ Real.log (1 + a / b) - a / (1 + a) + h r₀ by
    linarith
  rcases le_total (Real.exp (μ - 1)) (1 / (1 + a / b)) with hcaseA | hcaseB
  · have hr₀_eq : r₀ = 1 / (1 + a / b) := max_eq_left hcaseA
    rw [hr₀_eq]
    have hEq : Real.log (1 + a / b) - a / (1 + a) + h (1 / (1 + a / b)) =
        (a / (b + a)) * (Real.log (1 + a / b) - a / (1 + a)) := by
      simp only [h, μ, one_div, Real.log_inv]
      have h1a : 1 + a ≠ 0 := by positivity
      have hba : b + a ≠ 0 := by positivity
      have hMp_eq : 1 + a / b = (b + a) / b := by field_simp [hb.ne']
      rw [hMp_eq]
      field_simp [hb.ne', h1a, hba]
      ring
    rw [hEq]
    refine mul_nonneg (by positivity) ?_
    have hlog1 : a / (1 + a) ≤ Real.log (1 + a) := by
      have hpos1a : 0 < 1 + a := by positivity
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1a)
      rw [Real.log_inv] at this
      have hfrac : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp [hpos1a.ne']; ring
      linarith
    have hlog2 : Real.log (1 + a) ≤ Real.log (1 + a / b) := by
      apply Real.log_le_log (by positivity)
      have : a ≤ a / b := by
        rw [le_div_iff₀ hb]
        nlinarith
      linarith
    linarith
  · have hr₀_eq : r₀ = Real.exp (μ - 1) := max_eq_right hcaseB
    rw [hr₀_eq]
    let x : ℝ := 1 - μ
    let v : ℝ := (1 - b) / (1 + a)
    have hx_nonneg : 0 ≤ x := by
      simp only [x, μ, sub_nonneg, div_le_one (by positivity : (0 : ℝ) < 1 + a)]
      linarith
    have hx_lt1 : x < 1 := by
      simp only [x, μ]
      have : 0 < b / (1 + a) := by positivity
      linarith
    have hv_nonneg : 0 ≤ v := by
      simp only [v]
      exact div_nonneg (by linarith) (by positivity)
    have hv_lt1 : v < 1 := by
      simp only [v]
      rw [div_lt_one (by positivity : (0 : ℝ) < 1 + a)]
      linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have h1v_pos : 0 < 1 - v := by linarith
    have hMp_frac : 1 + a / b = (1 - v) / (1 - x) := by
      simp only [x, v, μ]
      have h1a : 1 + a ≠ 0 := by positivity
      field_simp [hb.ne', h1a]
      ring
    have ha_frac : a / (1 + a) = x - v := by
      simp only [x, v, μ]
      have h1a : 1 + a ≠ 0 := by positivity
      field_simp [h1a]
      ring
    let vstar : ℝ := 1 - (1 - x) * Real.exp x
    have hvstar_lt1 : vstar < 1 := by
      simp only [vstar]
      nlinarith [Real.exp_pos x]
    have hv_le : v ≤ vstar := by
      have h1 : (1 - x) / (1 - v) ≤ Real.exp (-x) := by
        have hMp_inv : 1 / (1 + a / b) = (1 - x) / (1 - v) := by
          rw [hMp_frac, one_div, inv_div]
        have hmu1 : μ - 1 = -x := by simp only [x]; ring
        rw [← hMp_inv, ← hmu1]
        exact hcaseB
      have h2 : (1 - x) * Real.exp x ≤ 1 - v := by
        rw [div_le_iff₀ h1v_pos] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
        have hcancel : Real.exp (-x) * (1 - v) * Real.exp x = 1 - v := by
          rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
      simp only [vstar]
      linarith
    have hh_anti : AntitoneOn (fun t : ℝ => Real.log (1 - t) + t) (Ico 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
      · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun t ht => (sub_pos.mpr (mem_Ico.mp ht).2).ne').add continuousOn_id
      · intro t ht
        rw [interior_Ico] at ht
        have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t := by
          have h := (Real.hasDerivAt_log (sub_pos.mpr (mem_Ioo.mp ht).2).ne').comp t
            ((hasDerivAt_id t).const_sub (1 : ℝ))
          simpa [Function.comp_def] using h
        exact (hd1.fun_add (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t := by
          have h := (Real.hasDerivAt_log (sub_pos.mpr (mem_Ioo.mp ht).2).ne').comp t
            ((hasDerivAt_id t).const_sub (1 : ℝ))
          simpa [Function.comp_def] using h
        rw [(hd1.fun_add (hasDerivAt_id' t)).deriv]
        have h1t : 0 < 1 - t := sub_pos.mpr (mem_Ioo.mp ht).2
        have hle1 : 1 - t ≤ 1 := by linarith [(mem_Ioo.mp ht).1]
        have : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ h1t).mpr hle1
        linarith
    have hvstar_nonneg : 0 ≤ vstar := le_trans hv_nonneg hv_le
    have hhv : Real.log (1 - vstar) + vstar ≤ Real.log (1 - v) + v :=
      hh_anti ⟨hv_nonneg, hv_lt1⟩ ⟨hvstar_nonneg, hvstar_lt1⟩ hv_le
    have hlog_vstar : Real.log (1 - vstar) = Real.log (1 - x) + x := by
      have h1 : 1 - vstar = (1 - x) * Real.exp x := by simp only [vstar]; ring
      rw [h1, Real.log_mul h1x_pos.ne' (Real.exp_pos x).ne', Real.log_exp]
    have hh_eval : h (Real.exp (μ - 1)) = 1 - x - Real.exp (-x) := by
      simp only [h, Real.log_exp]
      have hmu1 : μ - 1 = -x := by simp only [x]; ring
      have hmu_eq : μ = 1 - x := by simp only [x]; ring
      rw [hmu1, hmu_eq]
      ring
    rw [hMp_frac, Real.log_div h1v_pos.ne' h1x_pos.ne', ha_frac, hh_eval]
    have hF := exp_sub_linear_aux hx_nonneg
    rw [hlog_vstar] at hhv
    simp only [vstar] at hhv
    linarith

private lemma pointwise_ineq {a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hr : 1 / (1 + a / b) ≤ r) (_hq0 : 0 < q) (hq : q ≤ 1 + a * b) (hqr : b ^ 2 ≤ q * r) :
    Real.log ((1 + a * b) / (1 + a / b)) + (1 / (b * (1 + a))) * (q - 1) +
      (b / (1 + a)) * (r - 1) ≤ Real.log q + r * Real.log r := by
  have hMp_pos : 0 < 1 + a / b := by positivity
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hq_lo : b ^ 2 / r ≤ q := by
    rw [div_le_iff₀ hr_pos]
    linarith
  have hq_lo_pos : 0 < b ^ 2 / r := by positivity
  have hMq_pos : 0 < 1 + a * b := by positivity
  let lam : ℝ := 1 / (b * (1 + a))
  let ψ : ℝ → ℝ := fun y => Real.log y - lam * (y - 1)
  have hψ_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) ψ := by
    have hc1 : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
    have hc2 : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ => -(lam * (y - 1))) := by
      have h1 : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ => -(lam * y)) :=
        ((convexOn_id (convex_Ioi (0 : ℝ))).smul (by positivity : 0 ≤ lam)).neg.congr
          (fun y _ => by simp [smul_eq_mul])
      exact (h1.add (concaveOn_const lam (convex_Ioi (0 : ℝ)))).congr (fun y _ => by simp; ring)
    exact (hc1.add hc2).congr (fun y _ => by simp [ψ]; ring)
  have h1 := v1_nonneg ha hb hb1 hr
  have h2 := v2_nonneg ha hb hb1 hr
  have hlog_b2r : Real.log (b ^ 2 / r) = 2 * Real.log b - Real.log r := by
    rw [Real.log_div (pow_ne_zero 2 hb.ne') hr_pos.ne', Real.log_pow]
    ring
  have hv1' : Real.log ((1 + a * b) / (1 + a / b)) + (b / (1 + a)) * (r - 1) - r * Real.log r ≤
      ψ (b ^ 2 / r) := by
    simp only [ψ, lam, hlog_b2r]
    linarith
  have hv2' : Real.log ((1 + a * b) / (1 + a / b)) + (b / (1 + a)) * (r - 1) - r * Real.log r ≤
      ψ (1 + a * b) := by
    simp only [ψ, lam]
    linarith
  suffices hψq : Real.log ((1 + a * b) / (1 + a / b)) + (b / (1 + a)) * (r - 1) - r * Real.log r ≤
      ψ q by
    simp only [ψ, lam] at hψq
    linarith
  rcases eq_or_lt_of_le (le_trans hq_lo hq) with hEq | hlt
  · have : q = b ^ 2 / r := le_antisymm (hEq ▸ hq) hq_lo
    rw [this]
    exact hv1'
  · have hden : 0 < (1 + a * b) - b ^ 2 / r := by linarith
    let θ : ℝ := (q - b ^ 2 / r) / ((1 + a * b) - b ^ 2 / r)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
    have hθ1 : 0 ≤ 1 - θ := by
      simp only [θ, sub_nonneg, div_le_one hden]
      linarith
    have hcomb : (1 - θ) • (b ^ 2 / r) + θ • (1 + a * b) = q := by
      have hmul : θ * ((1 + a * b) - b ^ 2 / r) = q - b ^ 2 / r := div_mul_cancel₀ _ hden.ne'
      simp only [smul_eq_mul]
      linarith
    have hcv := hψ_conc.2 (mem_Ioi.mpr hq_lo_pos) (mem_Ioi.mpr hMq_pos) hθ1 hθ0 (by ring)
    rw [hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    have hlin : (1 - θ) * (Real.log ((1 + a * b) / (1 + a / b)) + (b / (1 + a)) * (r - 1) -
        r * Real.log r) + θ * (Real.log ((1 + a * b) / (1 + a / b)) + (b / (1 + a)) * (r - 1) -
        r * Real.log r) ≤ (1 - θ) * ψ (b ^ 2 / r) + θ * ψ (1 + a * b) :=
      add_le_add (mul_le_mul_of_nonneg_left hv1' hθ1) (mul_le_mul_of_nonneg_left hv2' hθ0)
    linarith

/-! ### Section 2: Measure theory on `unit`, CDF `cumulative p`, and pushforward `μ_p.map P = unit` -/

private lemma ae_Ioo_unit : ∀ᵐ x ∂unit, x ∈ Ioo (0 : ℝ) 1 := by
  have hIcc : ∀ᵐ x ∂unit, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne0 : ∀ᵐ x ∂unit, x ≠ (0 : ℝ) := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ x ≠ 0} ⊆ {0} := by intro x hx; simpa using hx
    refine measure_mono_null hsub ?_
    unfold unit
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  have hne1 : ∀ᵐ x ∂unit, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ x ≠ 1} ⊆ {1} := by intro x hx; simpa using hx
    refine measure_mono_null hsub ?_
    unfold unit
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  filter_upwards [hIcc, hne0, hne1] with x hx h0 h1
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩

private lemma unit_isFinite : IsFiniteMeasure unit := by
  unfold unit
  infer_instance

private lemma unit_univ : unit univ = 1 := by
  simp [unit, Real.volume_Icc]

private lemma integrable_density_of_bdd {f : ℝ → ℝ} (hf : AEMeasurable f unit)
    (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) (hfbdd : BddAbove (f '' Icc (0 : ℝ) 1)) :
    Integrable f unit := by
  have : IsFiniteMeasure unit := unit_isFinite
  refine Integrable.of_bound hf.aestronglyMeasurable (max (sSup (f '' Icc (0 : ℝ) 1)) 0) ?_
  filter_upwards [ae_Ioo_unit] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (hf0 x hx)]
  exact (le_csSup hfbdd ⟨x, Ioo_subset_Icc_self hx, rfl⟩).trans (le_max_left _ _)

private lemma one_le_sSup_density {f : ℝ → ℝ} (hf : AEMeasurable f unit)
    (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) (hfmass : (∫ x, f x ∂unit) = 1)
    (hfbdd : BddAbove (f '' Icc (0 : ℝ) 1)) :
    1 ≤ sSup (f '' Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure unit := unit_isFinite
  have hint := integrable_density_of_bdd hf hf0 hfbdd
  have hle : ∀ᵐ x ∂unit, f x ≤ sSup (f '' Icc (0 : ℝ) 1) := by
    filter_upwards [ae_Ioo_unit] with x hx
    exact le_csSup hfbdd ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  have hmono := integral_mono_ae hint (integrable_const _) hle
  rw [hfmass, integral_const, Measure.real_def, unit_univ] at hmono
  simpa using hmono

private lemma cumulative_zero (p : ℝ → ℝ) : cumulative p 0 = 0 := by
  simp [cumulative]

private lemma cumulative_one {p : ℝ → ℝ} (hpmass : (∫ x, p x ∂unit) = 1) :
    cumulative p 1 = 1 := by
  simpa [cumulative, unit] using hpmass

private lemma cumulative_sub_eq {p : ℝ → ℝ} (hpint : Integrable p unit)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    cumulative p y - cumulative p x = ∫ t in Ioc x y, p t := by
  have hsplit : Icc (0 : ℝ) y = Icc 0 x ∪ Ioc x y := (Icc_union_Ioc_eq_Icc hx hxy).symm
  have hdisj : Disjoint (Icc (0 : ℝ) x) (Ioc x y) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  have hpintOn : IntegrableOn p (Icc (0 : ℝ) 1) volume := hpint
  have hint1 : IntegrableOn p (Icc 0 x) volume :=
    hpintOn.mono_set (Icc_subset_Icc_right (hxy.trans hy))
  have hint2 : IntegrableOn p (Ioc x y) volume :=
    hpintOn.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hy))
  unfold cumulative
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  ring

private lemma cumulative_strictMonoOn {p : ℝ → ℝ} (hpint : Integrable p unit)
    (hp0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x) :
    StrictMonoOn (cumulative p) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  suffices hpos : 0 < ∫ t in Ioc x y, p t by
    linarith [cumulative_sub_eq hpint hx.1 hxy.le hy.2]
  have hpintOn : IntegrableOn p (Icc (0 : ℝ) 1) volume := hpint
  have hint : IntegrableOn p (Ioc x y) volume :=
    hpintOn.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc x y)] p := by
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc x y)), t ∈ Ioc x y :=
      ae_restrict_mem measurableSet_Ioc
    have hne : ∀ᵐ t ∂(volume.restrict (Ioc x y)), t ≠ y := by
      rw [ae_iff]
      refine measure_mono_null (show {t : ℝ | ¬ t ≠ y} ⊆ {y} by intro t ht; simpa using ht) ?_
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
    filter_upwards [hae, hne] with t ht hty
    exact (hp0 t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le (lt_of_le_of_ne ht.2 hty) hy.2⟩).le
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioo x y ⊆ Function.support p ∩ Ioc x y := by
    intro t ht
    refine ⟨(hp0 t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩).ne',
      ⟨ht.1, ht.2.le⟩⟩
  have hvol : 0 < volume (Ioo x y) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
  have hle : volume (Ioo x y) ≤ volume.restrict (Ioc x y) (Function.support p) := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono hsub
  exact lt_of_lt_of_le hvol hle

private lemma cumulative_continuousOn {p : ℝ → ℝ} (hpint : Integrable p unit)
    (hp0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x) (hpbdd : BddAbove (p '' Icc (0 : ℝ) 1)) :
    ContinuousOn (cumulative p) (Icc (0 : ℝ) 1) := by
  let M : ℝ := max (sSup (p '' Icc (0 : ℝ) 1)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpintOn : IntegrableOn p (Icc (0 : ℝ) 1) volume := hpint
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |cumulative p y - cumulative p x| ≤ M * |y - x| := by
    have hbound_le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        0 ≤ cumulative p v - cumulative p u ∧ cumulative p v - cumulative p u ≤ M * (v - u) := by
      intro u v hu huv hv
      rw [cumulative_sub_eq hpint hu huv hv]
      have hint : IntegrableOn p (Ioc u v) volume :=
        hpintOn.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu hv))
      have hae_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc u v)), t ∈ Ioc u v :=
        ae_restrict_mem measurableSet_Ioc
      have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioc u v)), t ≠ v := by
        rw [ae_iff]
        refine measure_mono_null (show {t : ℝ | ¬ t ≠ v} ⊆ {v} by intro t ht; simpa using ht) ?_
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc u v)] p := by
        filter_upwards [hae_Ioc, hae_ne] with t ht htv
        exact (hp0 t ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le (lt_of_le_of_ne ht.2 htv) hv⟩).le
      have hub : ∀ᵐ t ∂(volume.restrict (Ioc u v)), p t ≤ M := by
        filter_upwards [hae_Ioc] with t ht
        have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨hu.trans ht.1.le, ht.2.trans hv⟩
        exact (le_csSup hpbdd ⟨t, hmem, rfl⟩).trans (le_max_left _ _)
      constructor
      · exact integral_nonneg_of_ae hnn
      · have hle := integral_mono_ae hint (integrableOn_const (by simp)) hub
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul] at hle
        linarith
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · obtain ⟨h0, h1⟩ := hbound_le x y hx.1 hxy hy.2
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h1
    · obtain ⟨h0, h1⟩ := hbound_le y x hy.1 hyx hx.2
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h1
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / M, div_pos hε hM_pos, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |cumulative p y - cumulative p x|
      ≤ M * |y - x| := hlip x hx y hy
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma map_withDensity_cumulative {p : ℝ → ℝ} (hp : AEMeasurable p unit)
    (hp0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x) (hpmass : (∫ x, p x ∂unit) = 1)
    (hpbdd : BddAbove (p '' Icc (0 : ℝ) 1)) :
    (unit.withDensity (fun x => ENNReal.ofReal (p x))).map (cumulative p) = unit := by
  have : IsFiniteMeasure unit := unit_isFinite
  have hpint := integrable_density_of_bdd hp hp0 hpbdd
  have hpintOn : IntegrableOn p (Icc (0 : ℝ) 1) volume := hpint
  have hP0 := cumulative_zero p
  have hP1 := cumulative_one hpmass
  have hPmono := cumulative_strictMonoOn hpint hp0
  have hPcont := cumulative_continuousOn hpint hp0 hpbdd
  let P₀ : ℝ → ℝ := fun x => cumulative p (max 0 (min x 1))
  have hP₀_cont : Continuous P₀ := by
    have hclamp : Continuous (fun x : ℝ => max 0 (min x 1)) :=
      continuous_const.max (continuous_id.min continuous_const)
    have hmem : ∀ x : ℝ, max 0 (min x 1) ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    exact hPcont.comp_continuous hclamp hmem
  have hP₀_eq : ∀ x ∈ Icc (0 : ℝ) 1, P₀ x = cumulative p x := fun x hx => by
    simp only [P₀, min_eq_left hx.2, max_eq_right hx.1]
  let μp : Measure ℝ := unit.withDensity (fun x => ENNReal.ofReal (p x))
  have hμp_univ : μp univ = 1 := by
    simp only [μp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hpint]
    · rw [hpmass, ENNReal.ofReal_one]
    · filter_upwards [ae_Ioo_unit] with x hx
      exact (hp0 x hx).le
  have : IsFiniteMeasure μp := ⟨by rw [hμp_univ]; exact ENNReal.one_lt_top⟩
  have hμp_Icc : ∀ᵐ x ∂μp, x ∈ Icc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous unit _).ae_le (ae_restrict_mem measurableSet_Icc)
  have hmap_eq : μp.map (cumulative p) = μp.map P₀ := by
    refine Measure.map_congr ?_
    filter_upwards [hμp_Icc] with x hx
    exact (hP₀_eq x hx).symm
  rw [hmap_eq]
  have : IsFiniteMeasure (μp.map P₀) :=
    ⟨by rw [Measure.map_apply hP₀_cont.measurable MeasurableSet.univ, preimage_univ, hμp_univ]
        exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hP₀_cont.measurable measurableSet_Iic]
  by_cases hy0 : y < 0
  · have hempty : P₀ ⁻¹' Iic y = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hge : 0 ≤ P₀ x := by
        have hmem : max 0 (min x 1) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
        rw [← hP0]
        exact hPmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hmem hmem.1
      linarith
    have hunit0 : unit (Iic y) = 0 := by
      rw [unit, Measure.restrict_apply measurableSet_Iic]
      have : Iic y ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩; linarith
      rw [this, measure_empty]
    rw [hempty, measure_empty, hunit0]
  · push Not at hy0
    by_cases hy1 : 1 ≤ y
    · have huniv : P₀ ⁻¹' Iic y = univ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        have hle : P₀ x ≤ 1 := by
          have hmem : max 0 (min x 1) ∈ Icc (0 : ℝ) 1 :=
            ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
          rw [← hP1]
          exact hPmono.monotoneOn hmem ⟨zero_le_one, le_rfl⟩ hmem.2
        linarith
      have hunit1 : unit (Iic y) = 1 := by
        rw [unit, Measure.restrict_apply measurableSet_Iic]
        have : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
          inter_eq_right.mpr (fun x hx => hx.2.trans hy1)
        rw [this, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      rw [huniv, hμp_univ, hunit1]
    · push Not at hy1
      have hy_mem : y ∈ Icc (cumulative p 0) (cumulative p 1) := by
        rw [hP0, hP1]; exact ⟨hy0, hy1.le⟩
      obtain ⟨xy, hxy_mem, hPxy⟩ := intermediate_value_Icc zero_le_one hPcont hy_mem
      have hset_eq : (P₀ ⁻¹' Iic y) ∩ Icc (0 : ℝ) 1 = Icc 0 xy := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨hP_le, hx0, hx1⟩
          rw [hP₀_eq x ⟨hx0, hx1⟩, ← hPxy] at hP_le
          refine ⟨hx0, ?_⟩
          by_contra hgt
          push Not at hgt
          linarith [hPmono hxy_mem ⟨hx0, hx1⟩ hgt]
        · rintro ⟨hx0, hxle⟩
          refine ⟨?_, hx0, hxle.trans hxy_mem.2⟩
          rw [hP₀_eq x ⟨hx0, hxle.trans hxy_mem.2⟩, ← hPxy]
          exact hPmono.monotoneOn ⟨hx0, hxle.trans hxy_mem.2⟩ hxy_mem hxle
      have hμp_meas : μp (P₀ ⁻¹' Iic y) = μp (Icc 0 xy) := by
        rw [← hset_eq]
        refine measure_congr ?_
        filter_upwards [hμp_Icc] with x hx
        exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      rw [hμp_meas]
      have hμp_Icc_xy : μp (Icc 0 xy) = ENNReal.ofReal y := by
        simp only [μp, withDensity_apply _ measurableSet_Icc]
        rw [unit, Measure.restrict_restrict measurableSet_Icc,
            inter_eq_left.mpr (Icc_subset_Icc_right hxy_mem.2)]
        have hint_xy : IntegrableOn p (Icc 0 xy) volume :=
          hpintOn.mono_set (Icc_subset_Icc_right hxy_mem.2)
        have hnn_xy : 0 ≤ᵐ[volume.restrict (Icc 0 xy)] p := by
          have hsub : volume.restrict (Icc 0 xy) ≤ unit :=
            Measure.restrict_mono (Icc_subset_Icc_right hxy_mem.2) le_rfl
          filter_upwards [ae_mono hsub ae_Ioo_unit] with x hx
          exact (hp0 x hx).le
        rw [← ofReal_integral_eq_lintegral_ofReal hint_xy hnn_xy]
        change ENNReal.ofReal (cumulative p xy) = ENNReal.ofReal y
        rw [hPxy]
      have hunit_y : unit (Iic y) = ENNReal.ofReal y := by
        rw [unit, Measure.restrict_apply measurableSet_Iic]
        have : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 y := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hy1.le⟩⟩
        rw [this, Real.volume_Icc, sub_zero]
      rw [hμp_Icc_xy, hunit_y]

/-! ### Section 3: Main theorem -/

private theorem main_solution : type_of% @OMA.S_mo_446585.main := by
  intro p q b hp hq hp0 hq0 hpmass hqmass hpbdd hqbdd hb hb1 hBp a
  have : IsFiniteMeasure unit := unit_isFinite
  have hpint : Integrable p unit := integrable_density_of_bdd hp hp0 hpbdd
  have hqint : Integrable q unit := integrable_density_of_bdd hq hq0 hqbdd
  have hpsup_ge1 : 1 ≤ sSup (p '' Icc (0 : ℝ) 1) := one_le_sSup_density hp hp0 hpmass hpbdd
  have hqsup_ge1 : 1 ≤ sSup (q '' Icc (0 : ℝ) 1) := one_le_sSup_density hq hq0 hqmass hqbdd
  have ha_nonneg : 0 ≤ a :=
    le_trans (mul_nonneg hb.le (sub_nonneg.mpr hpsup_ge1)) (le_max_left _ _)
  have hp_le_Mp : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ 1 + a / b := fun x hx => by
    have h1 : p x ≤ sSup (p '' Icc (0 : ℝ) 1) := le_csSup hpbdd ⟨x, hx, rfl⟩
    have h2 : b * (sSup (p '' Icc (0 : ℝ) 1) - 1) ≤ a := le_max_left _ _
    have h3 : sSup (p '' Icc (0 : ℝ) 1) - 1 ≤ a / b := by
      rw [le_div_iff₀ hb]; linarith
    linarith
  have hq_le_Mq : ∀ x ∈ Icc (0 : ℝ) 1, q x ≤ 1 + a * b := fun x hx => by
    have h1 : q x ≤ sSup (q '' Icc (0 : ℝ) 1) := le_csSup hqbdd ⟨x, hx, rfl⟩
    have h2 : (sSup (q '' Icc (0 : ℝ) 1) - 1) / b ≤ a := le_max_right _ _
    have h3 : sSup (q '' Icc (0 : ℝ) 1) - 1 ≤ a * b := by
      rwa [div_le_iff₀ hb] at h2
    linarith
  let P : ℝ → ℝ := cumulative p
  have hP0 : P 0 = 0 := cumulative_zero p
  have hP1 : P 1 = 1 := cumulative_one hpmass
  have hPmono : StrictMonoOn P (Icc (0 : ℝ) 1) := cumulative_strictMonoOn hpint hp0
  have hPcont : ContinuousOn P (Icc (0 : ℝ) 1) := cumulative_continuousOn hpint hp0 hpbdd
  have hP_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, P x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hP0 ▸ hPmono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hx) hx.1,
     hP1 ▸ hPmono (Ioo_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2⟩
  let μp : Measure ℝ := unit.withDensity (fun x => ENNReal.ofReal (p x))
  have hmap : μp.map P = unit := map_withDensity_cumulative hp hp0 hpmass hpbdd
  have hP_aemeas : AEMeasurable P μp := by
    let P₀ : ℝ → ℝ := fun x => P (max 0 (min x 1))
    have hP₀_cont : Continuous P₀ :=
      hPcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
    refine hP₀_cont.measurable.aemeasurable.congr ?_
    have hIcc : ∀ᵐ x ∂μp, x ∈ Icc (0 : ℝ) 1 :=
      (withDensity_absolutelyContinuous unit _).ae_le (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hIcc] with x hx
    simp only [P₀, min_eq_left hx.2, max_eq_right hx.1]
  have hp_aemeas_e : AEMeasurable (fun x => ENNReal.ofReal (p x)) unit := hp.ennreal_ofReal
  have hp_lt_top : ∀ᵐ x ∂unit, ENNReal.ofReal (p x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  -- Unconditional integrability of `log ∘ q` on `unit` via pushforward `μp.map P = unit`
  have hlogq_aem : AEMeasurable (fun y => Real.log (q y)) unit :=
    Real.measurable_log.comp_aemeasurable hq
  have hlogq_int : Integrable (fun y => Real.log (q y)) unit := by
    refine ⟨hlogq_aem.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl1 : ∫⁻ y, ‖Real.log (q y)‖ₑ ∂unit = ∫⁻ x, ‖Real.log (q (P x))‖ₑ ∂μp := by
      conv_lhs => rw [← hmap]
      exact lintegral_map' (hlogq_aem.enorm.mono_ac (by rw [hmap])) hP_aemeas
    rw [hl1]
    have hl2 : ∫⁻ x, ‖Real.log (q (P x))‖ₑ ∂μp =
        ∫⁻ x, ENNReal.ofReal (p x) * ‖Real.log (q (P x))‖ₑ ∂unit := by
      have hae_comp : AEMeasurable (fun x => ‖Real.log (q (P x))‖ₑ) μp :=
        (hlogq_aem.enorm.mono_ac (by rw [hmap])).comp_aemeasurable hP_aemeas
      simpa using lintegral_withDensity_eq_lintegral_mul₀' hp_aemeas_e hae_comp
    rw [hl2]
    let Cbd : ℝ := (1 + a / b) * (Real.log (1 + a * b) + |2 * Real.log b|) + 1
    have hpt : ∀ᵐ x ∂unit, ENNReal.ofReal (p x) * ‖Real.log (q (P x))‖ₑ ≤ ENNReal.ofReal Cbd := by
      filter_upwards [ae_Ioo_unit] with x hx
      have hpx : 0 < p x := hp0 x hx
      have hPx : P x ∈ Ioo (0 : ℝ) 1 := hP_Ioo x hx
      have hqPx : 0 < q (P x) := hq0 (P x) hPx
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hpx.le]
      apply ENNReal.ofReal_le_ofReal
      have hup : p x * Real.log (q (P x)) ≤ (1 + a / b) * Real.log (1 + a * b) := by
        have h1 : Real.log (q (P x)) ≤ Real.log (1 + a * b) :=
          Real.log_le_log hqPx (hq_le_Mq (P x) (Ioo_subset_Icc_self hPx))
        have h2 : 0 ≤ Real.log (1 + a * b) := Real.log_nonneg (by nlinarith)
        calc p x * Real.log (q (P x)) ≤ p x * Real.log (1 + a * b) :=
              mul_le_mul_of_nonneg_left h1 hpx.le
          _ ≤ (1 + a / b) * Real.log (1 + a * b) :=
              mul_le_mul_of_nonneg_right (hp_le_Mp x (Ioo_subset_Icc_self hx)) h2
      have hlo : -(p x * Real.log (q (P x))) ≤ (1 + a / b) * |2 * Real.log b| + 1 := by
        have hratio : b ^ 2 * p x ≤ q (P x) := by
          have := hBp x hx
          rwa [le_div_iff₀ hpx] at this
        have hlog_ge : 2 * Real.log b + Real.log (p x) ≤ Real.log (q (P x)) := by
          have := Real.log_le_log (by positivity) hratio
          rw [Real.log_mul (pow_ne_zero 2 hb.ne') hpx.ne', Real.log_pow] at this
          push_cast at this
          linarith
        have hplogp : -1 ≤ p x * Real.log (p x) := by
          have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpx)
          rw [Real.log_inv] at this
          have h1 : p x * (1 - (p x)⁻¹) = p x - 1 := by field_simp [hpx.ne']
          have h2 := mul_le_mul_of_nonneg_left (show 1 - (p x)⁻¹ ≤ Real.log (p x) by linarith) hpx.le
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hpx.le
        rw [mul_add] at hmul
        have hle_b : -(p x * (2 * Real.log b)) ≤ (1 + a / b) * |2 * Real.log b| := by
          have h1 : -(p x * (2 * Real.log b)) ≤ p x * |2 * Real.log b| := by
            have := neg_le_abs (2 * Real.log b)
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right (hp_le_Mp x (Ioo_subset_Icc_self hx)) (abs_nonneg _))
        linarith
      rw [← abs_of_pos hpx, ← abs_mul, abs_le]
      have hlogMq_nn : 0 ≤ Real.log (1 + a * b) := Real.log_nonneg (by nlinarith)
      have hMp_nn : 0 ≤ 1 + a / b := by positivity
      constructor
      · simp only [Cbd]; nlinarith
      · simp only [Cbd]; nlinarith [abs_nonneg (2 * Real.log b)]
    calc ∫⁻ x, ENNReal.ofReal (p x) * ‖Real.log (q (P x))‖ₑ ∂unit
        ≤ ∫⁻ _x, ENNReal.ofReal Cbd ∂unit := lintegral_mono_ae hpt
      _ = ENNReal.ofReal Cbd * unit univ := lintegral_const _
      _ = ENNReal.ofReal Cbd := by rw [unit_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Pushforward integral identities for `q` and `log ∘ q`
  have hq_push_int : Integrable (fun x => p x * q (P x)) unit := by
    have h1 : Integrable (fun x => q (P x)) μp := by
      have hq' : Integrable q (μp.map P) := by rwa [hmap]
      exact (integrable_map_measure hq'.aestronglyMeasurable hP_aemeas).mp hq'
    have h2 : Integrable (fun x => (ENNReal.ofReal (p x)).toReal • q (P x)) unit :=
      (integrable_withDensity_iff_integrable_smul₀' hp_aemeas_e hp_lt_top).mp h1
    refine h2.congr ?_
    filter_upwards [ae_Ioo_unit] with x hx
    simp [smul_eq_mul, ENNReal.toReal_ofReal (hp0 x hx).le]
  have hq_push_eq : (∫ x, p x * q (P x) ∂unit) = 1 := by
    have h1 : (∫ x, p x * q (P x) ∂unit) = ∫ x, (ENNReal.ofReal (p x)).toReal • q (P x) ∂unit := by
      refine integral_congr_ae ?_
      filter_upwards [ae_Ioo_unit] with x hx
      simp [smul_eq_mul, ENNReal.toReal_ofReal (hp0 x hx).le]
    rw [h1, ← integral_withDensity_eq_integral_toReal_smul₀ hp_aemeas_e hp_lt_top]
    change (∫ x, q (P x) ∂μp) = 1
    rw [← integral_map hP_aemeas (by rw [hmap]; exact hq.aestronglyMeasurable), hmap, hqmass]
  have hlogq_push_int : Integrable (fun x => p x * Real.log (q (P x))) unit := by
    have h1 : Integrable (fun x => Real.log (q (P x))) μp := by
      have hq' : Integrable (fun y => Real.log (q y)) (μp.map P) := by rwa [hmap]
      exact (integrable_map_measure hq'.aestronglyMeasurable hP_aemeas).mp hq'
    have h2 : Integrable (fun x => (ENNReal.ofReal (p x)).toReal • Real.log (q (P x))) unit :=
      (integrable_withDensity_iff_integrable_smul₀' hp_aemeas_e hp_lt_top).mp h1
    refine h2.congr ?_
    filter_upwards [ae_Ioo_unit] with x hx
    simp [smul_eq_mul, ENNReal.toReal_ofReal (hp0 x hx).le]
  have hlogq_push_eq : (∫ x, p x * Real.log (q (P x)) ∂unit) = ∫ y, Real.log (q y) ∂unit := by
    have h1 : (∫ x, p x * Real.log (q (P x)) ∂unit) =
        ∫ x, (ENNReal.ofReal (p x)).toReal • Real.log (q (P x)) ∂unit := by
      refine integral_congr_ae ?_
      filter_upwards [ae_Ioo_unit] with x hx
      simp [smul_eq_mul, ENNReal.toReal_ofReal (hp0 x hx).le]
    rw [h1, ← integral_withDensity_eq_integral_toReal_smul₀ hp_aemeas_e hp_lt_top]
    change (∫ x, (fun y => Real.log (q y)) (P x) ∂μp) = ∫ y, Real.log (q y) ∂unit
    exact (integral_map hP_aemeas (by rw [hmap]; exact hlogq_aem.aestronglyMeasurable)).symm.trans (by rw [hmap])
  -- Negative part of `log (q / p)` always has finite lintegral
  have hneg_fin : (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit) < ∞ := by
    have hle : ∀ᵐ x ∂unit, ENNReal.ofReal (-Real.log (q x / p x)) ≤
        ENNReal.ofReal (Real.log (1 + a / b) + |Real.log (q x)|) := by
      filter_upwards [ae_Ioo_unit] with x hx
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_div (hq0 x hx).ne' (hp0 x hx).ne']
      have hp_log : Real.log (p x) ≤ Real.log (1 + a / b) :=
        Real.log_le_log (hp0 x hx) (hp_le_Mp x (Ioo_subset_Icc_self hx))
      have hq_abs : -Real.log (q x) ≤ |Real.log (q x)| := neg_le_abs _
      linarith
    have hint_ub : Integrable (fun x => Real.log (1 + a / b) + |Real.log (q x)|) unit :=
      (integrable_const _).add hlogq_int.abs
    have hnn_ub : 0 ≤ᵐ[unit] (fun x => Real.log (1 + a / b) + |Real.log (q x)|) :=
      Eventually.of_forall fun x => add_nonneg (Real.log_nonneg (by linarith [div_nonneg ha_nonneg hb.le])) (abs_nonneg _)
    calc ∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit
        ≤ ∫⁻ x, ENNReal.ofReal (Real.log (1 + a / b) + |Real.log (q x)|) ∂unit := lintegral_mono_ae hle
      _ = ENNReal.ofReal (∫ x, (Real.log (1 + a / b) + |Real.log (q x)|) ∂unit) :=
          (ofReal_integral_eq_lintegral_ofReal hint_ub hnn_ub).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  -- Split on integrability of `log ∘ p`
  by_cases hlogp_int : Integrable (fun x => Real.log (p x)) unit
  · left
    have hdiv_ae : (fun x => Real.log (q x / p x)) =ᵐ[unit] fun x => Real.log (q x) - Real.log (p x) := by
      filter_upwards [ae_Ioo_unit] with x hx
      exact Real.log_div (hq0 x hx).ne' (hp0 x hx).ne'
    have hdiv_int : Integrable (fun x => Real.log (q x / p x)) unit :=
      (hlogq_int.sub hlogp_int).congr hdiv_ae.symm
    refine ⟨hdiv_int, ?_⟩
    let C : ℝ := Real.log ((1 + a * b) / (1 + a / b))
    let lam : ℝ := 1 / (b * (1 + a))
    let mu : ℝ := b / (1 + a)
    have hpt : ∀ᵐ x ∂unit,
        C * p x + lam * (p x * q (P x) - p x) + mu * (1 - p x) ≤
          p x * Real.log (q (P x)) - Real.log (p x) := by
      filter_upwards [ae_Ioo_unit] with x hx
      have hpx : 0 < p x := hp0 x hx
      have hPx : P x ∈ Ioo (0 : ℝ) 1 := hP_Ioo x hx
      have hr : 1 / (1 + a / b) ≤ (p x)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hpx (hp_le_Mp x (Ioo_subset_Icc_self hx))
      have hqr : b ^ 2 ≤ q (P x) * (p x)⁻¹ := by
        simpa [div_eq_mul_inv] using hBp x hx
      have hineq := pointwise_ineq ha_nonneg hb hb1 hr (hq0 (P x) hPx)
        (hq_le_Mq (P x) (Ioo_subset_Icc_self hPx)) hqr
      have hmul := mul_le_mul_of_nonneg_left hineq hpx.le
      have hlog_inv : p x * ((p x)⁻¹ * Real.log (p x)⁻¹) = -Real.log (p x) := by
        rw [Real.log_inv, ← mul_assoc, mul_inv_cancel₀ hpx.ne', one_mul]
      have hpm1 : p x * ((p x)⁻¹ - 1) = 1 - p x := by
        field_simp [hpx.ne']
      calc C * p x + lam * (p x * q (P x) - p x) + mu * (1 - p x)
          = p x * (C + lam * (q (P x) - 1) + mu * ((p x)⁻¹ - 1)) := by
            rw [mul_add, mul_add, mul_left_comm (p x) mu, hpm1]; ring
        _ ≤ p x * (Real.log (q (P x)) + (p x)⁻¹ * Real.log (p x)⁻¹) := hmul
        _ = p x * Real.log (q (P x)) - Real.log (p x) := by rw [mul_add, hlog_inv]; ring
    have hA : Integrable (fun x => C * p x) unit := hpint.const_mul C
    have hB : Integrable (fun x => lam * (p x * q (P x) - p x)) unit :=
      (hq_push_int.sub hpint).const_mul lam
    have hAB : Integrable (fun x => C * p x + lam * (p x * q (P x) - p x)) unit := hA.add hB
    have hC : Integrable (fun x => mu * (1 - p x)) unit :=
      ((integrable_const (1 : ℝ)).sub hpint).const_mul mu
    have hint_lhs : Integrable (fun x => C * p x + lam * (p x * q (P x) - p x) + mu * (1 - p x)) unit :=
      hAB.add hC
    have hint_rhs : Integrable (fun x => p x * Real.log (q (P x)) - Real.log (p x)) unit :=
      hlogq_push_int.sub hlogp_int
    have hmono := integral_mono_ae hint_lhs hint_rhs hpt
    have hlhs_val : (∫ x, (C * p x + lam * (p x * q (P x) - p x) + mu * (1 - p x)) ∂unit) = C := by
      rw [integral_add hAB hC, integral_add hA hB,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_sub hq_push_int hpint, integral_sub (integrable_const (1 : ℝ)) hpint,
          integral_const, Measure.real_def, unit_univ, hpmass, hq_push_eq]
      simp
    have hrhs_val : (∫ x, (p x * Real.log (q (P x)) - Real.log (p x)) ∂unit) =
        ∫ x, Real.log (q x / p x) ∂unit := by
      rw [integral_sub hlogq_push_int hlogp_int, hlogq_push_eq, ← integral_sub hlogq_int hlogp_int,
          integral_congr_ae hdiv_ae.symm]
    linarith
  · right
    refine ⟨?_, hneg_fin⟩
    by_contra hpos_ne
    have hpos_lt : (∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) < ∞ :=
      lt_top_iff_ne_top.mpr hpos_ne
    apply hlogp_int
    have hlogp_aem : AEMeasurable (fun x => Real.log (p x)) unit :=
      Real.measurable_log.comp_aemeasurable hp
    refine ⟨hlogp_aem.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ᵐ x ∂unit, ‖Real.log (p x)‖ₑ ≤
        ENNReal.ofReal (Real.log (1 + a / b)) +
          ENNReal.ofReal (Real.log (q x / p x)) + ENNReal.ofReal |Real.log (q x)| := by
      filter_upwards [ae_Ioo_unit] with x hx
      rw [Real.enorm_eq_ofReal_abs]
      have h1 : 0 ≤ Real.log (1 + a / b) := Real.log_nonneg (by linarith [div_nonneg ha_nonneg hb.le])
      have h2 : |Real.log (p x)| ≤
          Real.log (1 + a / b) + max (Real.log (q x / p x)) 0 + |Real.log (q x)| := by
        rw [Real.log_div (hq0 x hx).ne' (hp0 x hx).ne', abs_le]
        have hp_up : Real.log (p x) ≤ Real.log (1 + a / b) :=
          Real.log_le_log (hp0 x hx) (hp_le_Mp x (Ioo_subset_Icc_self hx))
        have hq_lo : -Real.log (q x) ≤ |Real.log (q x)| := neg_le_abs _
        have hmax1 : Real.log (q x) - Real.log (p x) ≤ max (Real.log (q x) - Real.log (p x)) 0 :=
          le_max_left _ _
        have hmax2 : 0 ≤ max (Real.log (q x) - Real.log (p x)) 0 := le_max_right _ _
        constructor <;> linarith [abs_nonneg (Real.log (q x))]
      calc ENNReal.ofReal |Real.log (p x)|
          ≤ ENNReal.ofReal (Real.log (1 + a / b) + max (Real.log (q x / p x)) 0 + |Real.log (q x)|) :=
            ENNReal.ofReal_le_ofReal h2
        _ = ENNReal.ofReal (Real.log (1 + a / b)) +
              ENNReal.ofReal (max (Real.log (q x / p x)) 0) + ENNReal.ofReal |Real.log (q x)| := by
            rw [ENNReal.ofReal_add (by linarith [le_max_right (Real.log (q x / p x)) 0]) (abs_nonneg _),
                ENNReal.ofReal_add h1 (le_max_right _ _)]
        _ = ENNReal.ofReal (Real.log (1 + a / b)) +
              ENNReal.ofReal (Real.log (q x / p x)) + ENNReal.ofReal |Real.log (q x)| := by
            congr 2
            simp [ENNReal.ofReal_max]
    have hlogq_abs_lt : (∫⁻ x, ENNReal.ofReal |Real.log (q x)| ∂unit) < ∞ := by
      have := hlogq_int.2
      rw [HasFiniteIntegral] at this
      simpa [Real.enorm_eq_ofReal_abs] using this
    have hconst_lt : (∫⁻ _x, ENNReal.ofReal (Real.log (1 + a / b)) ∂unit) < ∞ := by
      rw [lintegral_const, unit_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    have hmeas1 : AEMeasurable (fun _ : ℝ => ENNReal.ofReal (Real.log (1 + a / b))) unit :=
      aemeasurable_const
    have hmeas2 : AEMeasurable (fun x => ENNReal.ofReal (Real.log (q x / p x))) unit :=
      (Real.measurable_log.comp_aemeasurable (hq.div hp)).ennreal_ofReal
    have hmeas12 : AEMeasurable (fun x => ENNReal.ofReal (Real.log (1 + a / b)) +
        ENNReal.ofReal (Real.log (q x / p x))) unit := hmeas1.add hmeas2
    calc ∫⁻ x, ‖Real.log (p x)‖ₑ ∂unit
        ≤ ∫⁻ x, (ENNReal.ofReal (Real.log (1 + a / b)) +
            ENNReal.ofReal (Real.log (q x / p x)) + ENNReal.ofReal |Real.log (q x)|) ∂unit :=
          lintegral_mono_ae hpt
      _ = (∫⁻ _x, ENNReal.ofReal (Real.log (1 + a / b)) ∂unit) +
            (∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) +
            (∫⁻ x, ENNReal.ofReal |Real.log (q x)| ∂unit) := by
          rw [lintegral_add_left' hmeas12, lintegral_add_left' hmeas1]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hconst_lt, hpos_lt⟩, hlogq_abs_lt⟩

end OMAProof_mo_446585

theorem OMA.solution : type_of% @OMA.S_mo_446585.main :=
  OMAProof_mo_446585.main_solution
