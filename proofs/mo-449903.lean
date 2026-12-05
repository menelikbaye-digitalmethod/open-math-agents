import OMAStatements.S_mo_449903
import Mathlib

/-!
# Disproof of mo-449903

We refute `OMA.S_mo_449903.main`:
1. The uniform measure on the open cube `Ω = (0, 1)^n` satisfies the logarithmic Sobolev
   inequality `Ent_μ(f^2) ≤ 4 ∫ |∇f|^2 dμ` (`1D` proof via `u log u - u + 1 ≤ (u - 1)^2`
   and IVT + FTC + AM-GM, tensorized to `n` dimensions by induction using `δ`-regularized
   subadditivity of entropy).
2. In dimension `n = 60` with `V(x) = M ∑_{i=1}^{59} (x_i - x_0)^2` (`M = 10^6`),
   the log-concave perturbation `ν_V` concentrates `x_1, ..., x_59` near `x_0`, so the
   test function `f(x) = 1 + (1/10)(x̄ - 1/2)` satisfies `4 ∫ |∇f|^2 dν_V = 1/1500`
   while `Ent_{ν_V}(f^2) ≥ (9/20) Var_{ν_V}(f^2) ≥ 1368/1000000 > 1/1500`.
-/

open MeasureTheory Filter

namespace OMA.P_mo_449903

open OMA.S_mo_449903

section OneDimLSI

private lemma u_log_u_le (u : ℝ) (hu : 0 ≤ u) : u * Real.log u - u + 1 ≤ (u - 1) ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hpos
    nlinarith

private lemma u_log_u_lower (a b : ℝ)
    (ha0 : 9 / 10 ≤ a) (ha1 : a ≤ 111 / 100) (hb0 : 9 / 10 ≤ b) (hb1 : b ≤ 111 / 100) :
    (9 / 20 : ℝ) * (a - b) ^ 2 ≤ a * Real.log a - b * Real.log b - (Real.log b + 1) * (a - b) := by
  have hphi : ∀ x ∈ Set.uIcc b a,
      HasDerivAt (fun t => t * Real.log t - b * Real.log b - (Real.log b + 1) * (t - b))
        (Real.log x - Real.log b) x := by
    intro x hx
    have hx_pos : 0 < x := by
      rcases Set.mem_uIcc.mp hx with ⟨hbx, _⟩ | ⟨hax, _⟩ <;> linarith
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have hd1' : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      refine hd1.congr_deriv ?_
      field_simp [hx_pos.ne']
    have hd2 : HasDerivAt (fun t : ℝ => (Real.log b + 1) * (t - b)) (Real.log b + 1) x := by
      simpa using ((hasDerivAt_id x).sub_const b).const_mul (Real.log b + 1)
    have hd3 : HasDerivAt (fun t => t * Real.log t - b * Real.log b - (Real.log b + 1) * (t - b))
        ((Real.log x + 1) - (Real.log b + 1)) x :=
      (hd1'.sub_const (b * Real.log b)).sub hd2
    exact hd3.congr_deriv (by ring)
  have hcont : ContinuousOn (fun x => Real.log x - Real.log b) (Set.uIcc b a) := by
    intro x hx
    have hx_pos : 0 < x := by
      rcases Set.mem_uIcc.mp hx with ⟨hbx, _⟩ | ⟨hax, _⟩ <;> linarith
    exact ((Real.continuousAt_log hx_pos.ne').sub continuousAt_const).continuousWithinAt
  have hftc : a * Real.log a - b * Real.log b - (Real.log b + 1) * (a - b) =
      ∫ t in b..a, (Real.log t - Real.log b) := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hphi hcont.intervalIntegrable
    simp only [sub_self, mul_zero] at heq
    linarith
  rw [hftc]
  have hlog_inv : ∀ c d : ℝ, 9 / 10 ≤ c → c ≤ d → d ≤ 111 / 100 →
      (9 / 10 : ℝ) * (d - c) ≤ Real.log d - Real.log c := by
    intro c d hc0 hcd hd1
    have hlog_eq : Real.log d - Real.log c = ∫ s in c..d, s⁻¹ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
      · intro s hs
        have hs0 : 0 < s := by rw [Set.uIcc_of_le hcd] at hs; linarith [hs.1]
        exact Real.hasDerivAt_log hs0.ne'
      · refine ContinuousOn.intervalIntegrable fun s hs => ?_
        have hs0 : 0 < s := by rw [Set.uIcc_of_le hcd] at hs; linarith [hs.1]
        exact (continuousAt_inv₀ hs0.ne').continuousWithinAt
    rw [hlog_eq]
    have hlin : (9 / 10 : ℝ) * (d - c) = ∫ _ in c..d, (9 / 10 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hlin]
    refine intervalIntegral.integral_mono_on hcd intervalIntegrable_const ?_ ?_
    · refine ContinuousOn.intervalIntegrable fun s hs => ?_
      have hs0 : 0 < s := by rw [Set.uIcc_of_le hcd] at hs; linarith [hs.1]
      exact (continuousAt_inv₀ hs0.ne').continuousWithinAt
    · intro s hs
      have hs1 : s ≤ 111 / 100 := hs.2.trans hd1
      have hs0 : 0 < s := by linarith [hc0, hs.1]
      have h1 : (9 / 10 : ℝ) ≤ (111 / 100 : ℝ)⁻¹ := by norm_num
      exact h1.trans (inv_anti₀ hs0 hs1)
  rcases le_total b a with hba | hab
  · have hlin_int : ∫ t in b..a, (9 / 10 : ℝ) * (t - b) = (9 / 20 : ℝ) * (a - b) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc b a,
          HasDerivAt (fun s => (9 / 20 : ℝ) * (s - b) ^ 2) ((9 / 10 : ℝ) * (t - b)) t := by
        intro t _
        have hd0 : HasDerivAt (fun s => (9 / 20 : ℝ) * (s - b) ^ 2)
            ((9 / 20 : ℝ) * ((2 : ℝ) * (t - b) ^ (2 - 1) * 1)) t :=
          (((hasDerivAt_id t).sub_const b).pow 2).const_mul (9 / 20 : ℝ)
        exact hd0.congr_deriv (by norm_num; ring)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun t : ℝ => (9 / 10 : ℝ) * (t - b))).intervalIntegrable b a)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at h1
      exact h1
    rw [← hlin_int]
    refine intervalIntegral.integral_mono_on hba
      ((by fun_prop : Continuous (fun t : ℝ => (9 / 10 : ℝ) * (t - b))).intervalIntegrable b a)
      hcont.intervalIntegrable ?_
    intro t ht
    exact hlog_inv b t hb0 ht.1 (ht.2.trans ha1)
  · rw [intervalIntegral.integral_symm a b]
    have hneg : -∫ t in a..b, (Real.log t - Real.log b) = ∫ t in a..b, (Real.log b - Real.log t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hneg]
    have hlin_int : ∫ t in a..b, (9 / 10 : ℝ) * (b - t) = (9 / 20 : ℝ) * (a - b) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun s => -(9 / 20 : ℝ) * (b - s) ^ 2) ((9 / 10 : ℝ) * (b - t)) t := by
        intro t _
        have h0 := (hasDerivAt_const t b).sub (hasDerivAt_id t)
        have hd0 : HasDerivAt (fun s => -(9 / 20 : ℝ) * (b - s) ^ 2)
            (-(9 / 20 : ℝ) * ((2 : ℝ) * (b - t) ^ (2 - 1) * (0 - 1))) t :=
          (h0.pow 2).const_mul (-(9 / 20 : ℝ))
        exact hd0.congr_deriv (by norm_num; ring)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun t : ℝ => (9 / 10 : ℝ) * (b - t))).intervalIntegrable a b)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_sub] at h1
      linarith [h1, show (b - a) ^ 2 = (a - b) ^ 2 by ring]
    rw [← hlin_int]
    refine intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous (fun t : ℝ => (9 / 10 : ℝ) * (b - t))).intervalIntegrable a b)
      ?_ ?_
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      have ht0 : 0 < t := by rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
      exact (continuousAt_const.sub (Real.continuousAt_log ht0.ne')).continuousWithinAt
    · intro t ht
      exact hlog_inv t b (ha0.trans ht.1) ht.2 hb1

private lemma integral_Ioo_zero_one (f : ℝ → ℝ) :
    ∫ x, f x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integral_Ioo_cauchy_schwarz (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, a t * b t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, (a t) ^ 2) * (∫ t in (0 : ℝ)..1, (b t) ^ 2) := by
  let A := ∫ t in (0 : ℝ)..1, (a t) ^ 2
  let B := ∫ t in (0 : ℝ)..1, a t * b t
  let C := ∫ t in (0 : ℝ)..1, (b t) ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg (a t)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg (b t)
  have ha2_int : IntervalIntegrable (fun t => (a t) ^ 2) volume 0 1 :=
    (ha.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hab_int : IntervalIntegrable (fun t => a t * b t) volume 0 1 :=
    (ha.mul hb).intervalIntegrable_of_Icc zero_le_one
  have hb2_int : IntervalIntegrable (fun t => (b t) ^ 2) volume 0 1 :=
    (hb.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A + 2 * r * B + C := by
    intro r
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (r * a t + b t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have hexp : ∫ t in (0 : ℝ)..1, (r * a t + b t) ^ 2 = r ^ 2 * A + 2 * r * B + C := by
      have hfun : (fun t => (r * a t + b t) ^ 2) =
          fun t => r ^ 2 * (a t) ^ 2 + 2 * r * (a t * b t) + (b t) ^ 2 := by
        ext t; ring
      rw [hfun, intervalIntegral.integral_add ((ha2_int.const_mul _).add (hab_int.const_mul _)) hb2_int,
        intervalIntegral.integral_add (ha2_int.const_mul _) (hab_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_contra hgt
    push Not at hgt
    have hB_ne : B ≠ 0 := by
      intro hB0
      change A * C < B ^ 2 at hgt
      rw [← hA0, zero_mul, hB0] at hgt
      norm_num at hgt
    have := hquad ((-C - 1) / (2 * B))
    rw [← hA0, mul_zero, zero_add] at this
    have hsimp : 2 * ((-C - 1) / (2 * B)) * B + C = -1 := by
      field_simp [hB_ne]
      ring
    linarith
  · have := hquad (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']
      ring
    rw [hsimp] at this
    have h1 : B ^ 2 / A ≤ C := by linarith
    rwa [div_le_iff₀ hA_pos, mul_comm] at h1

private lemma lsi_oneD (g g' : ℝ → ℝ)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hcont' : ContinuousOn g' (Set.Icc (0 : ℝ) 1)) :
    let μ₁ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    (∫ x, (g x) ^ 2 * Real.log ((g x) ^ 2) ∂μ₁) -
        (∫ x, (g x) ^ 2 ∂μ₁) * Real.log (∫ x, (g x) ^ 2 ∂μ₁) ≤
      4 * ∫ x, (g' x) ^ 2 ∂μ₁ := by
  intro μ₁
  dsimp only [μ₁]
  simp_rw [integral_Ioo_zero_one]
  set C : ℝ := ∫ x in (0 : ℝ)..1, (g x) ^ 2
  have hC_nn : 0 ≤ C :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg (g x)
  have hg2_cont : ContinuousOn (fun x => (g x) ^ 2) (Set.Icc 0 1) := hcont.pow 2
  have hg'2_cont : ContinuousOn (fun x => (g' x) ^ 2) (Set.Icc 0 1) := hcont'.pow 2
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hg_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < (g x) ^ 2 := sq_pos_iff.mpr hne
      have hc_nhds : ∀ᶠ t in nhdsWithin x (Set.Icc (0 : ℝ) 1), (g x) ^ 2 / 2 ≤ (g t) ^ 2 :=
        (hg2_cont.continuousWithinAt hx).eventually (le_mem_nhds (by linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc_nhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hc_nhds
      let a' := max 0 (x - δ / 2)
      let b' := min 1 (x + δ / 2)
      have ha'0 : 0 ≤ a' := le_max_left _ _
      have hb'1 : b' ≤ 1 := min_le_left _ _
      have ha'_lt : a' < b' := by
        simp only [a', b', lt_min_iff, max_lt_iff]
        refine ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
      have hsub : ∀ t ∈ Set.Icc a' b', (g x) ^ 2 / 2 ≤ (g t) ^ 2 := by
        intro t ht
        refine hδ ?_ ⟨by linarith [ht.1, ha'0], by linarith [ht.2, hb'1]⟩
        rw [Real.dist_eq, abs_lt]
        have h1 : x - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
        have h2 : t ≤ x + δ / 2 := ht.2.trans (min_le_right _ _)
        constructor <;> linarith
      have h_int_pos : (b' - a') * ((g x) ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
        have h1 : (b' - a') * ((g x) ^ 2 / 2) = ∫ _ in a'..b', (g x) ^ 2 / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [h1]
        have h2 : ∫ _ in a'..b', (g x) ^ 2 / 2 ≤ ∫ t in a'..b', (g t) ^ 2 :=
          intervalIntegral.integral_mono_on ha'_lt.le intervalIntegrable_const
            ((hg2_cont.mono (Set.Icc_subset_Icc ha'0 hb'1)).intervalIntegrable_of_Icc ha'_lt.le) hsub
        have h3 : ∫ t in a'..b', (g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 :=
          intervalIntegral.integral_mono_interval ha'0 ha'_lt.le hb'1
            (ae_of_all _ fun t => sq_nonneg (g t)) (hg2_cont.intervalIntegrable_of_Icc zero_le_one)
        exact h2.trans h3
      have hprod_pos : 0 < (b' - a') * ((g x) ^ 2 / 2) := mul_pos (sub_pos.mpr ha'_lt) (by linarith)
      linarith [hC0]
    have hlhs0 : ∫ x in (0 : ℝ)..1, (g x) ^ 2 * Real.log ((g x) ^ 2) = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        simp [hg_zero x hx]
      · simp
    rw [hlhs0, ← hC0]
    simp only [zero_mul, sub_zero]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg (g' x))
  · let s := Real.sqrt C
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hC_pos
    have hs_sq : s ^ 2 = C := Real.sq_sqrt hC_pos.le
    let h : ℝ → ℝ := fun x => g x / s
    let h' : ℝ → ℝ := fun x => g' x / s
    have hh_cont : ContinuousOn h (Set.Icc 0 1) := hcont.div_const s
    have hh'_cont : ContinuousOn h' (Set.Icc 0 1) := hcont'.div_const s
    have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' x) x :=
      fun x hx => (hderiv x hx).div_const s
    have hh2_int : ∫ x in (0 : ℝ)..1, (h x) ^ 2 = 1 := by
      have heq : (fun x => (h x) ^ 2) = fun x => C⁻¹ * (g x) ^ 2 := by
        ext x; simp only [h, div_pow, hs_sq]; ring
      simp_rw [heq, intervalIntegral.integral_const_mul]
      change C⁻¹ * C = 1
      field_simp [hC_pos.ne']
    have hex_x₀ : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, (h x₀) ^ 2 = 1 := by
      have hh2_cont : ContinuousOn (fun x => (h x) ^ 2) (Set.Icc (0 : ℝ) 1) := hh_cont.pow 2
      have hnot_lt : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, (h x) ^ 2 < 1 := by
        intro hlt
        obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hh2_cont
        have hm_lt : (h xmax) ^ 2 < 1 := hlt xmax hxmax_mem
        have hle_int : ∫ x in (0 : ℝ)..1, (h x) ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (h xmax) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one (hh2_cont.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun x hx => hxmax (by simpa using hx)
        rw [hh2_int, intervalIntegral.integral_const, smul_eq_mul] at hle_int
        linarith
      have hnot_gt : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 < (h x) ^ 2 := by
        intro hgt
        obtain ⟨xmin, hxmin_mem, hxmin⟩ :=
          isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ hh2_cont
        have hm_gt : 1 < (h xmin) ^ 2 := hgt xmin hxmin_mem
        have hge_int : ∫ _ in (0 : ℝ)..1, (h xmin) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (h x) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            (hh2_cont.intervalIntegrable_of_Icc zero_le_one) fun x hx => hxmin (by simpa using hx)
        rw [hh2_int, intervalIntegral.integral_const, smul_eq_mul] at hge_int
        linarith
      push Not at hnot_lt hnot_gt
      obtain ⟨a, ha, ha_ge⟩ := hnot_lt
      obtain ⟨b, hb, hb_le⟩ := hnot_gt
      rcases le_total a b with hab | hba
      · obtain ⟨x₀, hx₀, hx₀_eq⟩ := intermediate_value_Icc' hab
          (hh2_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)) ⟨hb_le, ha_ge⟩
        exact ⟨x₀, Set.Icc_subset_Icc ha.1 hb.2 hx₀, hx₀_eq⟩
      · obtain ⟨x₀, hx₀, hx₀_eq⟩ := intermediate_value_Icc hba
          (hh2_cont.mono (Set.Icc_subset_Icc hb.1 ha.2)) ⟨hb_le, ha_ge⟩
        exact ⟨x₀, Set.Icc_subset_Icc hb.1 ha.2 hx₀, hx₀_eq⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := hex_x₀
    set J : ℝ := ∫ x in (0 : ℝ)..1, (h' x) ^ 2
    have hJ_nn : 0 ≤ J :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg (h' x)
    have hh_ent_le : ∫ x in (0 : ℝ)..1, (h x) ^ 2 * Real.log ((h x) ^ 2) ≤ 4 * J := by
      have hpw_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ((h x) ^ 2 - 1) ^ 2 ≤ 4 * J := by
        intro x hx
        have hftc : (h x) ^ 2 - 1 = ∫ t in x₀..x, 2 * h t * h' t := by
          have hd : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt (fun s => (h s) ^ 2) (2 * h t * h' t) t := by
            intro t ht
            have ht' : t ∈ Set.Icc (0 : ℝ) 1 := (Set.uIcc_subset_Icc hx₀_mem hx) ht
            have hd0 := (hh_deriv t ht').pow 2
            exact hd0.congr_deriv (by norm_num; try ring)
          have hi_cont : ContinuousOn (fun t => 2 * h t * h' t) (Set.uIcc x₀ x) :=
            (((hh_cont.const_mul 2).mul hh'_cont).mono (Set.uIcc_subset_Icc hx₀_mem hx)).congr
              (fun _ _ => rfl)
          have hi : IntervalIntegrable (fun t => 2 * h t * h' t) volume x₀ x :=
            hi_cont.intervalIntegrable
          simpa [hx₀_eq] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
        have habs_int : ContinuousOn (fun t => 2 * |h t| * |h' t|) (Set.Icc 0 1) :=
          ((hh_cont.abs.const_mul 2).mul hh'_cont.abs)
        have habs_le : |(h x) ^ 2 - 1| ≤ ∫ t in (0 : ℝ)..1, 2 * |h t| * |h' t| := by
          rw [hftc]
          have hcon : (fun t => ‖2 * h t * h' t‖) = fun t => 2 * |h t| * |h' t| := by
            ext t; simp [Real.norm_eq_abs]
          rcases le_total x₀ x with hle | hle
          · calc |∫ t in x₀..x, 2 * h t * h' t|
                = ‖∫ t in x₀..x, 2 * h t * h' t‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ t in x₀..x, ‖2 * h t * h' t‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hle
              _ = ∫ t in x₀..x, 2 * |h t| * |h' t| := by simp_rw [hcon]
              _ ≤ ∫ t in (0 : ℝ)..1, 2 * |h t| * |h' t| :=
                  intervalIntegral.integral_mono_interval hx₀_mem.1 hle hx.2
                    (ae_of_all _ fun t => by positivity) (habs_int.intervalIntegrable_of_Icc zero_le_one)
          · rw [intervalIntegral.integral_symm x x₀, abs_neg]
            calc |∫ t in x..x₀, 2 * h t * h' t|
                = ‖∫ t in x..x₀, 2 * h t * h' t‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ t in x..x₀, ‖2 * h t * h' t‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hle
              _ = ∫ t in x..x₀, 2 * |h t| * |h' t| := by simp_rw [hcon]
              _ ≤ ∫ t in (0 : ℝ)..1, 2 * |h t| * |h' t| :=
                  intervalIntegral.integral_mono_interval hx.1 hle hx₀_mem.2
                    (ae_of_all _ fun t => by positivity) (habs_int.intervalIntegrable_of_Icc zero_le_one)
        have hcs := integral_Ioo_cauchy_schwarz (fun t => |h t|) (fun t => |h' t|)
          hh_cont.abs hh'_cont.abs
        have ha2_eq : ∫ t in (0 : ℝ)..1, |h t| ^ 2 = 1 := by simpa [sq_abs] using hh2_int
        have hb2_eq : ∫ t in (0 : ℝ)..1, |h' t| ^ 2 = J := by simp_rw [sq_abs]; rfl
        rw [ha2_eq, hb2_eq, one_mul] at hcs
        have h2int : ∫ t in (0 : ℝ)..1, 2 * |h t| * |h' t| = 2 * ∫ t in (0 : ℝ)..1, |h t| * |h' t| := by
          have : (fun t => 2 * |h t| * |h' t|) = fun t => 2 * (|h t| * |h' t|) := by ext t; ring
          rw [this, intervalIntegral.integral_const_mul]
        rw [h2int] at habs_le
        have hsq1 : ((h x) ^ 2 - 1) ^ 2 ≤ (2 * ∫ t in (0 : ℝ)..1, |h t| * |h' t|) ^ 2 := by
          have h1 : |(h x) ^ 2 - 1| ^ 2 ≤ (2 * ∫ t in (0 : ℝ)..1, |h t| * |h' t|) ^ 2 := by
            nlinarith [abs_nonneg ((h x) ^ 2 - 1)]
          simpa [sq_abs] using h1
        have hsq2 : (2 * ∫ t in (0 : ℝ)..1, |h t| * |h' t|) ^ 2 = 4 * (∫ t in (0 : ℝ)..1, |h t| * |h' t|) ^ 2 := by
          ring
        linarith
      have hint_diff : ∫ x in (0 : ℝ)..1, ((h x) ^ 2 * Real.log ((h x) ^ 2) - (h x) ^ 2 + 1) ≤
          ∫ x in (0 : ℝ)..1, ((h x) ^ 2 - 1) ^ 2 := by
        have hcont_l : ContinuousOn (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2) - (h x) ^ 2 + 1)
            (Set.Icc 0 1) :=
          ((Real.continuous_mul_log.comp_continuousOn (hh_cont.pow 2)).sub (hh_cont.pow 2)).add
            continuousOn_const
        have hcont_r : ContinuousOn (fun x => ((h x) ^ 2 - 1) ^ 2) (Set.Icc 0 1) :=
          ((hh_cont.pow 2).sub continuousOn_const).pow 2
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_l.intervalIntegrable_of_Icc zero_le_one)
          (hcont_r.intervalIntegrable_of_Icc zero_le_one) ?_
        intro x _
        exact u_log_u_le ((h x) ^ 2) (sq_nonneg (h x))
      have hint_r : ∫ x in (0 : ℝ)..1, ((h x) ^ 2 - 1) ^ 2 ≤ 4 * J := by
        have hcont_r : ContinuousOn (fun x => ((h x) ^ 2 - 1) ^ 2) (Set.Icc 0 1) :=
          ((hh_cont.pow 2).sub continuousOn_const).pow 2
        have h1 : ∫ x in (0 : ℝ)..1, ((h x) ^ 2 - 1) ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (4 * J : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont_r.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const hpw_le
        simpa [intervalIntegral.integral_const] using h1
      have hint_l : ∫ x in (0 : ℝ)..1, ((h x) ^ 2 * Real.log ((h x) ^ 2) - (h x) ^ 2 + 1) =
          ∫ x in (0 : ℝ)..1, (h x) ^ 2 * Real.log ((h x) ^ 2) := by
        have hi1 : IntervalIntegrable (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2)) volume 0 1 :=
          (Real.continuous_mul_log.comp_continuousOn (hh_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one
        have hi2 : IntervalIntegrable (fun x => (h x) ^ 2) volume 0 1 :=
          (hh_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
        have hi3 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
        have hfun : (fun x => (h x) ^ 2 * Real.log ((h x) ^ 2) - (h x) ^ 2 + 1) =
            fun x => ((h x) ^ 2 * Real.log ((h x) ^ 2) - (h x) ^ 2) + 1 := rfl
        rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2, hh2_int, intervalIntegral.integral_const]
        simp
      linarith
    have hscale_lhs : (∫ x in (0 : ℝ)..1, (g x) ^ 2 * Real.log ((g x) ^ 2)) - C * Real.log C =
        C * ∫ x in (0 : ℝ)..1, (h x) ^ 2 * Real.log ((h x) ^ 2) := by
      have hfun : (fun x => (g x) ^ 2 * Real.log ((g x) ^ 2)) =
          fun x => C * ((h x) ^ 2 * Real.log ((h x) ^ 2)) + (C * Real.log C) * (h x) ^ 2 := by
        ext x
        by_cases hx : h x = 0
        · have hgx : g x = 0 := by
            have : g x / s = 0 := hx
            exact (div_eq_zero_iff.mp this).resolve_right hs_pos.ne'
          simp [hx, hgx]
        · have hgx_eq : (g x) ^ 2 = C * (h x) ^ 2 := by
            simp only [h, div_pow, hs_sq]
            field_simp [hC_pos.ne']
          have hh2_pos : 0 < (h x) ^ 2 := sq_pos_iff.mpr hx
          rw [hgx_eq, Real.log_mul hC_pos.ne' hh2_pos.ne']
          ring
      have hi_a : IntervalIntegrable (fun x => C * ((h x) ^ 2 * Real.log ((h x) ^ 2))) volume 0 1 :=
        ((Real.continuous_mul_log.comp_continuousOn (hh_cont.pow 2)).const_mul C).intervalIntegrable_of_Icc
          zero_le_one
      have hi_b : IntervalIntegrable (fun x => (C * Real.log C) * (h x) ^ 2) volume 0 1 :=
        ((hh_cont.pow 2).const_mul _).intervalIntegrable_of_Icc zero_le_one
      rw [hfun, intervalIntegral.integral_add hi_a hi_b, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hh2_int]
      ring
    have hscale_rhs : 4 * ∫ x in (0 : ℝ)..1, (g' x) ^ 2 = C * (4 * J) := by
      have hfun : (fun x => (g' x) ^ 2) = fun x => C * (h' x) ^ 2 := by
        ext x; simp only [h', div_pow, hs_sq]; field_simp [hC_pos.ne']
      rw [hfun, intervalIntegral.integral_const_mul]
      change 4 * (C * J) = C * (4 * J)
      ring
    rw [hscale_lhs, hscale_rhs]
    exact mul_le_mul_of_nonneg_left hh_ent_le hC_nn

end OneDimLSI

section Tensorization

private def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1}

private def piCubeSet (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1

private noncomputable def piCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioo (0 : ℝ) 1))

private lemma isOpen_cube (n : ℕ) : IsOpen (cube n) := by
  have h1 : cube n = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)) ⁻¹' piCubeSet n := by
    ext x; simp [cube, piCubeSet]
  rw [h1]
  exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).continuous

private lemma convex_cube (n : ℕ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [Set.mem_Ioo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxi hyi ⊢
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : b = 1 := by linarith
      subst this; linarith
    · have : 0 < a * x i := mul_pos ha_pos hxi.1
      have : 0 ≤ b * y i := mul_nonneg hb hyi.1.le
      linarith
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : b = 1 := by linarith
      subst this; linarith
    · have : a * x i < a * 1 := mul_lt_mul_of_pos_left hxi.2 ha_pos
      have : b * y i ≤ b * 1 := mul_le_mul_of_nonneg_left hyi.2.le hb
      linarith

private lemma isBounded_cube (n : ℕ) : Bornology.IsBounded (cube n) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  refine ⟨Real.sqrt n + 1, fun x hx => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := hx i
      simp only [Set.mem_Ioo, Real.norm_eq_abs] at hxi ⊢
      have : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (x i)]
    have hsum' : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (n : ℝ) := hsum.trans_eq (by simp)
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnonneg : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [Real.sqrt_nonneg n]

private lemma nonempty_cube (n : ℕ) : (cube n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ => 1 / 2), fun _ => by norm_num⟩

private lemma piCubeMeasure_eq_restrict (n : ℕ) :
    piCubeMeasure n = volume.restrict (piCubeSet n) := by
  unfold piCubeMeasure
  refine Measure.pi_eq (μ := fun _ : Fin n => volume.restrict (Set.Ioo (0 : ℝ) 1)) fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.pi Set.univ s ∩ piCubeSet n = Set.pi Set.univ fun i => s i ∩ Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp [piCubeSet]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hinter, show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_pi (fun _ : Fin n => (volume : Measure ℝ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i), Set.inter_comm]

private lemma volume_cube (n : ℕ) : volume (cube n) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hpre : WithLp.toLp 2 ⁻¹' cube n = piCubeSet n := by
    ext u; simp [cube, piCubeSet]
  rw [← hmp.measure_preimage (isOpen_cube n).measurableSet.nullMeasurableSet, hpre,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    piCubeSet, Measure.pi_pi (fun _ : Fin n => (volume : Measure ℝ))]
  simp [Real.volume_Ioo]

private lemma unifMeasure_cube_eq (n : ℕ) :
    unifMeasure (cube n) = volume.restrict (cube n) := by
  simp [unifMeasure, volume_cube n]

private lemma measurePreserving_toLp_cube (n : ℕ) :
    MeasurePreserving (WithLp.toLp 2) (piCubeMeasure n) (unifMeasure (cube n)) := by
  rw [unifMeasure_cube_eq, piCubeMeasure_eq_restrict]
  have hpre : WithLp.toLp 2 ⁻¹' cube n = piCubeSet n := by
    ext u; simp [cube, piCubeSet]
  rw [← hpre]
  exact (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage (isOpen_cube n).measurableSet

private instance isProbabilityMeasure_piCube (n : ℕ) : IsProbabilityMeasure (piCubeMeasure n) := by
  rw [piCubeMeasure_eq_restrict]
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    piCubeSet, Measure.pi_pi (fun _ : Fin n => (volume : Measure ℝ))]
  simp [Real.volume_Ioo]

private instance isProbabilityMeasure_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num

private lemma tensor_lsi_pi (n : ℕ) :
    ∀ (g : (Fin n → ℝ) → ℝ) (dg : (Fin n → ℝ) → Fin n → ℝ),
      Continuous g →
      (∀ i : Fin n, ∀ y : Fin n → ℝ, HasDerivAt (fun t => g (Function.update y i t)) (dg y i) (y i)) →
      (∀ i : Fin n, Continuous (fun y => dg y i)) →
      (∫ y, (g y) ^ 2 * Real.log ((g y) ^ 2) ∂(piCubeMeasure n)) -
          (∫ y, (g y) ^ 2 ∂(piCubeMeasure n)) * Real.log (∫ y, (g y) ^ 2 ∂(piCubeMeasure n)) ≤
        4 * ∫ y, (∑ i : Fin n, (dg y i) ^ 2) ∂(piCubeMeasure n) := by
  induction n with
  | zero =>
    intro g dg hg _ _
    have hconst : ∀ y : Fin 0 → ℝ, g y = g 0 := fun y => congrArg g (Subsingleton.elim y 0)
    simp_rw [hconst]
    have hprob : (piCubeMeasure 0) Set.univ = 1 := measure_univ
    simp [integral_const]
  | succ n ih =>
    intro g dg hg hderiv hcont_dg
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let μₙ : Measure (Fin n → ℝ) := piCubeMeasure n
    let μ_prod : Measure (ℝ × (Fin n → ℝ)) := μ₁.prod μₙ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
    have hmp : MeasurePreserving e (piCubeMeasure (n + 1)) μ_prod :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
    have hmp_symm : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
        μ_prod (piCubeMeasure (n + 1)) := by
      have heinv : (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = ⇑e.symm := by
        ext p i
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.insertNthEquiv]
      rw [heinv]
      exact hmp.symm
    have hcompact : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hm_pi : ∀ h_fn : (Fin (n + 1) → ℝ) → ℝ, Continuous h_fn →
        Integrable h_fn (piCubeMeasure (n + 1)) := by
      intro h_fn hc
      have hsupp : ∀ᵐ x ∂(piCubeMeasure (n + 1)),
          x ∈ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
        rw [piCubeMeasure_eq_restrict]
        dsimp only [piCubeSet]
        rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
        refine ae_of_all _ fun x hx i _ => ?_
        have hxi := hx i (Set.mem_univ i)
        exact Set.Ioo_subset_Icc_self hxi
      have hne : (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1).Nonempty :=
        ⟨0, fun _ _ => by simp⟩
      obtain ⟨xmax, _, hxmax⟩ := hcompact.exists_isMaxOn hne hc.norm.continuousOn
      refine Integrable.of_bound hc.aestronglyMeasurable ‖h_fn xmax‖ ?_
      filter_upwards [hsupp] with x hx
      exact hxmax hx
    have hcons_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hm_prod : ∀ h_fn : (Fin (n + 1) → ℝ) → ℝ, Continuous h_fn →
        Integrable (fun p : ℝ × (Fin n → ℝ) => h_fn (Fin.cons p.1 p.2)) μ_prod := by
      intro h_fn hc
      exact (hmp_symm.integrable_comp hc.aestronglyMeasurable).mpr (hm_pi h_fn hc)
    have h_rewrite : ∀ h_fn : (Fin (n + 1) → ℝ) → ℝ, Continuous h_fn →
        ∫ y, h_fn y ∂(piCubeMeasure (n + 1)) = ∫ y, ∫ t, h_fn (Fin.cons t y) ∂μ₁ ∂μₙ := by
      intro h_fn hc
      rw [← hmp_symm.map_eq, integral_map hcons_cont.measurable.aemeasurable hc.aestronglyMeasurable]
      rw [integral_prod_symm _ (hm_prod h_fn hc)]
    let G : (Fin n → ℝ) → ℝ := fun y => ∫ t, (g (Fin.cons t y)) ^ 2 ∂μ₁
    have hm_g2 : Continuous (fun x => (g x) ^ 2) := hg.pow 2
    have hm_g2log : Continuous (fun x => (g x) ^ 2 * Real.log ((g x) ^ 2)) :=
      Real.continuous_mul_log.comp hm_g2
    have hm_dg_sum : Continuous (fun x => ∑ i : Fin (n + 1), (dg x i) ^ 2) :=
      continuous_finsetSum _ fun i _ => (hcont_dg i).pow 2
    have hG_cont : Continuous G := by
      rw [continuous_iff_seqContinuous]
      intro u y₀ hu
      change Tendsto (fun k => ∫ t, (g (Fin.cons t (u k))) ^ 2 ∂μ₁) atTop
        (nhds (∫ t, (g (Fin.cons t y₀)) ^ 2 ∂μ₁))
      have hcb_set : Set.pi Set.univ (fun i : Fin n => Set.Icc (y₀ i - 1) (y₀ i + 1)) ∈ nhds y₀ := by
        refine set_pi_mem_nhds Set.finite_univ fun i _ => ?_
        exact Icc_mem_nhds (by linarith) (by linarith)
      let K : Set (Fin (n + 1) → ℝ) :=
        Set.pi Set.univ (Fin.cons (Set.Icc (0 : ℝ) 1) (fun i => Set.Icc (y₀ i - 1) (y₀ i + 1)))
      have hK_comp : IsCompact K := by
        refine isCompact_univ_pi fun i => Fin.cases isCompact_Icc (fun _ => isCompact_Icc) i
      have hK_ne : K.Nonempty :=
        ⟨Fin.cons 0 y₀, fun i _ => Fin.cases (by simp) (fun j => by simp) i⟩
      obtain ⟨xmax, _, hxmax⟩ := hK_comp.exists_isMaxOn hK_ne (hm_g2.norm.continuousOn)
      have hev : ∀ᶠ k in atTop, u k ∈ Set.pi Set.univ (fun i => Set.Icc (y₀ i - 1) (y₀ i + 1)) :=
        hu.eventually hcb_set
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      suffices Tendsto (fun k => ∫ t, (g (Fin.cons t (u (k + N)))) ^ 2 ∂μ₁) atTop
          (nhds (∫ t, (g (Fin.cons t y₀)) ^ 2 ∂μ₁)) by
        rw [← tendsto_add_atTop_iff_nat N]
        exact this
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖(g xmax) ^ 2‖)
        (fun k => (hm_g2.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
        (integrable_const _) ?_ ?_
      · intro k
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun t ht => ?_
        have hmem : Fin.cons t (u (k + N)) ∈ K := by
          intro i _
          refine Fin.cases ?_ (fun j => ?_) i
          · exact Set.Ioo_subset_Icc_self ht
          · exact hN (k + N) (by omega) j (Set.mem_univ j)
        exact hxmax hmem
      · refine ae_of_all _ fun t => ?_
        have hc : Continuous (fun y : Fin n → ℝ => (g (Fin.cons t y)) ^ 2) :=
          hm_g2.comp (hcons_cont.comp (continuous_const.prodMk continuous_id))
        exact (hc.tendsto y₀).comp (hu.comp (tendsto_add_atTop_nat N))
    have hG_int_eq : ∫ y, G y ∂μₙ = ∫ x, (g x) ^ 2 ∂(piCubeMeasure (n + 1)) :=
      (h_rewrite (fun x => (g x) ^ 2) hm_g2).symm
    have hEnt_decomp :
        (∫ x, (g x) ^ 2 * Real.log ((g x) ^ 2) ∂(piCubeMeasure (n + 1))) -
          (∫ x, (g x) ^ 2 ∂(piCubeMeasure (n + 1))) *
            Real.log (∫ x, (g x) ^ 2 ∂(piCubeMeasure (n + 1))) =
        (∫ y, ((∫ t, (g (Fin.cons t y)) ^ 2 * Real.log ((g (Fin.cons t y)) ^ 2) ∂μ₁) -
            G y * Real.log (G y)) ∂μₙ) +
          ((∫ y, G y * Real.log (G y) ∂μₙ) - (∫ y, G y ∂μₙ) * Real.log (∫ y, G y ∂μₙ)) := by
      rw [h_rewrite _ hm_g2log, ← hG_int_eq]
      have hm_n : ∀ h_fn : (Fin n → ℝ) → ℝ, Continuous h_fn → Integrable h_fn μₙ := by
        intro h_fn hc
        have hcomp_n : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hne_n : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1).Nonempty :=
          ⟨0, fun _ _ => by simp⟩
        obtain ⟨xmax, _, hxmax⟩ := hcomp_n.exists_isMaxOn hne_n hc.norm.continuousOn
        refine Integrable.of_bound hc.aestronglyMeasurable ‖h_fn xmax‖ ?_
        dsimp only [μₙ]
        rw [piCubeMeasure_eq_restrict]
        dsimp only [piCubeSet]
        rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
        refine ae_of_all _ fun y hy => hxmax fun i _ => Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
      have hi_g2log : Integrable (fun y => ∫ t, (g (Fin.cons t y)) ^ 2 * Real.log ((g (Fin.cons t y)) ^ 2) ∂μ₁) μₙ :=
        (hm_prod _ hm_g2log).integral_prod_right
      have hi_Glog : Integrable (fun y => G y * Real.log (G y)) μₙ :=
        hm_n _ (Real.continuous_mul_log.comp hG_cont)
      rw [integral_sub hi_g2log hi_Glog]
      ring
    have h_first :
        (∫ y, ((∫ t, (g (Fin.cons t y)) ^ 2 * Real.log ((g (Fin.cons t y)) ^ 2) ∂μ₁) -
            G y * Real.log (G y)) ∂μₙ) ≤
          4 * ∫ y, ∫ t, (dg (Fin.cons t y) 0) ^ 2 ∂μ₁ ∂μₙ := by
      have hm_n : ∀ h_fn : (Fin n → ℝ) → ℝ, Continuous h_fn → Integrable h_fn μₙ := by
        intro h_fn hc
        have hcomp_n : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hne_n : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1).Nonempty :=
          ⟨0, fun _ _ => by simp⟩
        obtain ⟨xmax, _, hxmax⟩ := hcomp_n.exists_isMaxOn hne_n hc.norm.continuousOn
        refine Integrable.of_bound hc.aestronglyMeasurable ‖h_fn xmax‖ ?_
        dsimp only [μₙ]
        rw [piCubeMeasure_eq_restrict]
        dsimp only [piCubeSet]
        rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
        refine ae_of_all _ fun y hy => hxmax fun i _ => Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
      have hi_g2log : Integrable (fun y => ∫ t, (g (Fin.cons t y)) ^ 2 * Real.log ((g (Fin.cons t y)) ^ 2) ∂μ₁) μₙ :=
        (hm_prod _ hm_g2log).integral_prod_right
      have hi_Glog : Integrable (fun y => G y * Real.log (G y)) μₙ :=
        hm_n _ (Real.continuous_mul_log.comp hG_cont)
      have hi_dg0 : Integrable (fun y => ∫ t, (dg (Fin.cons t y) 0) ^ 2 ∂μ₁) μₙ :=
        (hm_prod _ ((hcont_dg 0).pow 2)).integral_prod_right
      rw [← integral_const_mul]
      refine integral_mono (hi_g2log.sub hi_Glog) (hi_dg0.const_mul 4) fun y => ?_
      have hc_t : Continuous (fun t => g (Fin.cons t y)) :=
        hg.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
      have hc'_t : Continuous (fun t => dg (Fin.cons t y) 0) :=
        (hcont_dg 0).comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
      have hd_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s => g (Fin.cons s y)) (dg (Fin.cons t y) 0) t := by
        intro t _
        have hfun : (fun s => g (Fin.cons s y)) =
            fun s => g (Function.update (Fin.cons (α := fun _ => ℝ) t y) 0 s) := by
          ext s
          congr 1
          ext i
          refine Fin.cases (by simp) (fun j => by simp) i
        rw [hfun]
        exact hderiv 0 (Fin.cons (α := fun _ => ℝ) t y)
      simpa [G] using lsi_oneD (fun t => g (Fin.cons t y)) (fun t => dg (Fin.cons t y) 0)
        hc_t.continuousOn hd_t hc'_t.continuousOn
    have h_second_delta : ∀ δ : ℝ, 0 < δ →
        (∫ y, (G y + δ ^ 2) * Real.log (G y + δ ^ 2) ∂μₙ) -
          (∫ y, (G y + δ ^ 2) ∂μₙ) * Real.log (∫ y, (G y + δ ^ 2) ∂μₙ) ≤
        4 * ∫ y, ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ ∂μₙ := by
      intro δ hδ
      let Hδ : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (G y + δ ^ 2)
      have hGδ_pos : ∀ y : Fin n → ℝ, 0 < G y + δ ^ 2 := fun y => by
        have hG_nn : 0 ≤ G y := integral_nonneg fun t => sq_nonneg _
        positivity
      have hHδ_pos : ∀ y : Fin n → ℝ, 0 < Hδ y := fun y => Real.sqrt_pos.mpr (hGδ_pos y)
      have hHδ_cont : Continuous Hδ := (hG_cont.add continuous_const).sqrt
      let dG : (Fin n → ℝ) → Fin n → ℝ := fun y j =>
        ∫ t, 2 * g (Fin.cons t y) * dg (Fin.cons t y) j.succ ∂μ₁
      let dHδ : (Fin n → ℝ) → Fin n → ℝ := fun y j => dG y j / (2 * Hδ y)
      have hdG_deriv : ∀ j : Fin n, ∀ y : Fin n → ℝ,
          HasDerivAt (fun s => G (Function.update y j s) + δ ^ 2) (dG y j) (y j) := by
        intro j y
        refine (HasDerivAt.add_const (δ ^ 2) ?_)
        let s_nb : Set ℝ := Set.Ioo (y j - 1) (y j + 1)
        have hs_mem : s_nb ∈ nhds (y j) := Ioo_mem_nhds (by linarith) (by linarith)
        let K : Set (Fin (n + 1) → ℝ) :=
          Set.pi Set.univ (Fin.cons (Set.Icc (0 : ℝ) 1)
            (fun i => Set.Icc (y i - 1) (y i + 1)))
        have hK_comp : IsCompact K :=
          isCompact_univ_pi fun i => Fin.cases isCompact_Icc (fun _ => isCompact_Icc) i
        have hK_ne : K.Nonempty := ⟨Fin.cons 0 y, fun i _ => Fin.cases (by simp) (fun _ => by simp) i⟩
        let F' : ℝ → ℝ → ℝ := fun s t =>
          2 * g (Fin.cons t (Function.update y j s)) * dg (Fin.cons t (Function.update y j s)) j.succ
        have hF'_cont : Continuous (fun x : Fin (n + 1) → ℝ => 2 * g x * dg x j.succ) :=
          ((hg.const_mul 2).mul (hcont_dg j.succ))
        obtain ⟨xmax, _, hxmax⟩ := hK_comp.exists_isMaxOn hK_ne hF'_cont.norm.continuousOn
        have hF_meas : ∀ᶠ s in nhds (y j),
            AEStronglyMeasurable (fun t => (g (Fin.cons t (Function.update y j s))) ^ 2) μ₁ :=
          Eventually.of_forall fun s =>
            (hm_g2.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        have hF_int : Integrable (fun t => (g (Fin.cons t (Function.update y j (y j)))) ^ 2) μ₁ := by
          have : Continuous (fun t => (g (Fin.cons t (Function.update y j (y j)))) ^ 2) :=
            hm_g2.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
          exact this.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hF'_meas : AEStronglyMeasurable (F' (y j)) μ₁ :=
          (hF'_cont.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        have hbound : ∀ᵐ t ∂μ₁, ∀ s ∈ s_nb, ‖F' s t‖ ≤ ‖2 * g xmax * dg xmax j.succ‖ := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          refine ae_of_all _ fun t ht s hs => ?_
          have hmem : Fin.cons t (Function.update y j s) ∈ K := by
            intro i _
            refine Fin.cases (Set.Ioo_subset_Icc_self ht) (fun k => ?_) i
            by_cases hk : k = j
            · subst hk; simp only [Fin.cons_succ, Function.update_self]; exact Set.Ioo_subset_Icc_self hs
            · simp only [Fin.cons_succ, Function.update_of_ne hk]; exact ⟨by linarith, by linarith⟩
          exact hxmax hmem
        have hdiff_t : ∀ᵐ t ∂μ₁, ∀ s ∈ s_nb,
            HasDerivAt (fun u => (g (Fin.cons t (Function.update y j u))) ^ 2) (F' s t) s := by
          refine ae_of_all _ fun t s _ => ?_
          have hfun : (fun u => g (Fin.cons t (Function.update y j u)) ^ 2) =
              fun u => g (Function.update (Fin.cons (α := fun _ => ℝ) t (Function.update y j s)) j.succ u) ^ 2 := by
            ext u
            congr 2
            ext i
            refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]) (fun k => ?_) i
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk]
          rw [hfun]
          have hd1 := hderiv j.succ (Fin.cons (α := fun _ => ℝ) t (Function.update y j s))
          have hd2 := hd1.pow 2
          have hpt : Fin.cons (α := fun _ => ℝ) t (Function.update y j s) j.succ = s := by simp
          rw [hpt] at hd2
          refine hd2.congr_deriv ?_
          norm_num
          simp [F']
        have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
          hF'_meas hbound (integrable_const _) hdiff_t
        have hcon_eq : (∫ a, F' (y j) a ∂μ₁) = dG y j := by
          refine integral_congr_ae (ae_of_all _ fun a => ?_)
          simp only [F', Function.update_eq_self]
        rw [hcon_eq] at hres
        simpa [G, Function.update_eq_self] using hres.2
      have hdG_cont : ∀ j : Fin n, Continuous (fun y => dG y j) := by
        intro j
        rw [continuous_iff_seqContinuous]
        intro u y₀ hu
        have hcb_set : Set.pi Set.univ (fun i : Fin n => Set.Icc (y₀ i - 1) (y₀ i + 1)) ∈ nhds y₀ :=
          set_pi_mem_nhds Set.finite_univ fun i _ => Icc_mem_nhds (by linarith) (by linarith)
        let K : Set (Fin (n + 1) → ℝ) :=
          Set.pi Set.univ (Fin.cons (Set.Icc (0 : ℝ) 1) (fun i => Set.Icc (y₀ i - 1) (y₀ i + 1)))
        have hK_comp : IsCompact K :=
          isCompact_univ_pi fun i => Fin.cases isCompact_Icc (fun _ => isCompact_Icc) i
        have hK_ne : K.Nonempty := ⟨Fin.cons 0 y₀, fun i _ => Fin.cases (by simp) (fun _ => by simp) i⟩
        have hF'_cont : Continuous (fun x : Fin (n + 1) → ℝ => 2 * g x * dg x j.succ) :=
          (hg.const_mul 2).mul (hcont_dg j.succ)
        obtain ⟨xmax, _, hxmax⟩ := hK_comp.exists_isMaxOn hK_ne hF'_cont.norm.continuousOn
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually hcb_set)
        suffices Tendsto (fun k => ∫ t, 2 * g (Fin.cons t (u (k + N))) *
            dg (Fin.cons t (u (k + N))) j.succ ∂μ₁) atTop
            (nhds (∫ t, 2 * g (Fin.cons t y₀) * dg (Fin.cons t y₀) j.succ ∂μ₁)) by
          rw [← tendsto_add_atTop_iff_nat N]
          exact this
        refine tendsto_integral_of_dominated_convergence (fun _ => ‖2 * g xmax * dg xmax j.succ‖)
          (fun k => (hF'_cont.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
          (integrable_const _) ?_ ?_
        · intro k
          rw [ae_restrict_iff' measurableSet_Ioo]
          refine ae_of_all _ fun t ht => hxmax fun i _ => Fin.cases (Set.Ioo_subset_Icc_self ht)
            (fun l => (hN (k + N) (by omega)) l (Set.mem_univ l)) i
        · refine ae_of_all _ fun t => ?_
          have hc : Continuous (fun y => 2 * g (Fin.cons t y) * dg (Fin.cons t y) j.succ) :=
            hF'_cont.comp (hcons_cont.comp (continuous_const.prodMk continuous_id))
          exact (hc.tendsto y₀).comp (hu.comp (tendsto_add_atTop_nat N))
      have hdHδ_deriv : ∀ j : Fin n, ∀ y : Fin n → ℝ,
          HasDerivAt (fun s => Hδ (Function.update y j s)) (dHδ y j) (y j) := by
        intro j y
        have hne : G (Function.update y j (y j)) + δ ^ 2 ≠ 0 := by
          rw [Function.update_eq_self]
          exact (hGδ_pos y).ne'
        simpa [Hδ, dHδ, Function.update_eq_self] using (hdG_deriv j y).sqrt hne
      have hdHδ_cont : ∀ j : Fin n, Continuous (fun y => dHδ y j) := fun j =>
        (hdG_cont j).div ((hHδ_cont.const_mul 2)) fun y => (mul_pos two_pos (hHδ_pos y)).ne'
      have h_ih := ih Hδ dHδ hHδ_cont hdHδ_deriv hdHδ_cont
      have hHδ2 : ∀ y, (Hδ y) ^ 2 = G y + δ ^ 2 := fun y => Real.sq_sqrt (hGδ_pos y).le
      simp_rw [hHδ2] at h_ih
      have hgrad_le : ∀ y : Fin n → ℝ,
          (∑ j : Fin n, (dHδ y j) ^ 2) ≤ ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ := by
        intro y
        have hterm : ∀ j : Fin n, (dHδ y j) ^ 2 ≤ ∫ t, (dg (Fin.cons t y) j.succ) ^ 2 ∂μ₁ := by
          intro j
          have ha_c : ContinuousOn (fun t => g (Fin.cons t y)) (Set.Icc 0 1) :=
            (hg.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
          have hb_c : ContinuousOn (fun t => dg (Fin.cons t y) j.succ) (Set.Icc 0 1) :=
            ((hcont_dg j.succ).comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
          have hcs := integral_Ioo_cauchy_schwarz (fun t => g (Fin.cons t y))
            (fun t => dg (Fin.cons t y) j.succ) ha_c hb_c
          simp_rw [← integral_Ioo_zero_one] at hcs
          have hdG_eq : dG y j = 2 * ∫ t, g (Fin.cons t y) * dg (Fin.cons t y) j.succ ∂μ₁ := by
            have hfun : (fun t => 2 * g (Fin.cons t y) * dg (Fin.cons t y) j.succ) =
                fun t => 2 * (g (Fin.cons t y) * dg (Fin.cons t y) j.succ) := by ext t; ring
            simp_rw [dG, hfun, integral_const_mul]
          have hHδ_sq : (Hδ y) ^ 2 = G y + δ ^ 2 := Real.sq_sqrt (hGδ_pos y).le
          have hcs2 : (∫ t, g (Fin.cons t y) * dg (Fin.cons t y) j.succ ∂μ₁) ^ 2 ≤
              (Hδ y) ^ 2 * ∫ t, (dg (Fin.cons t y) j.succ) ^ 2 ∂μ₁ := by
            have h1 : G y ≤ (Hδ y) ^ 2 := by linarith [sq_nonneg δ]
            have h2 : 0 ≤ ∫ t, (dg (Fin.cons t y) j.succ) ^ 2 ∂μ₁ :=
              integral_nonneg fun t => sq_nonneg _
            calc (∫ t, g (Fin.cons t y) * dg (Fin.cons t y) j.succ ∂μ₁) ^ 2
                ≤ G y * ∫ t, (dg (Fin.cons t y) j.succ) ^ 2 ∂μ₁ := hcs
              _ ≤ (Hδ y) ^ 2 * ∫ t, (dg (Fin.cons t y) j.succ) ^ 2 ∂μ₁ :=
                  mul_le_mul_of_nonneg_right h1 h2
          rw [show dHδ y j = (∫ t, g (Fin.cons t y) * dg (Fin.cons t y) j.succ ∂μ₁) / Hδ y by
            simp only [dHδ, hdG_eq]; field_simp [(hHδ_pos y).ne']]
          rw [div_pow, div_le_iff₀ (pow_pos (hHδ_pos y) 2)]
          linarith
        have hsum_int : ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ =
            ∑ j : Fin n, ∫ t, (dg (Fin.cons t y) j.succ) ^ 2 ∂μ₁ := by
          refine integral_finsetSum _ fun j _ => ?_
          have hc : Continuous (fun t => (dg (Fin.cons t y) j.succ) ^ 2) :=
            ((hcont_dg j.succ).pow 2).comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
          exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [hsum_int]
        exact Finset.sum_le_sum fun j _ => hterm j
      have hm_n : ∀ h_fn : (Fin n → ℝ) → ℝ, Continuous h_fn → Integrable h_fn μₙ := by
        intro h_fn hc
        have hcomp_n : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hne_n : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1).Nonempty :=
          ⟨0, fun _ _ => by simp⟩
        obtain ⟨xmax, _, hxmax⟩ := hcomp_n.exists_isMaxOn hne_n hc.norm.continuousOn
        refine Integrable.of_bound hc.aestronglyMeasurable ‖h_fn xmax‖ ?_
        dsimp only [μₙ]
        rw [piCubeMeasure_eq_restrict]
        dsimp only [piCubeSet]
        rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
        refine ae_of_all _ fun y hy => hxmax fun i _ => Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
      have hi_dH : Integrable (fun y => ∑ j : Fin n, (dHδ y j) ^ 2) μₙ :=
        hm_n _ (continuous_finsetSum _ fun j _ => (hdHδ_cont j).pow 2)
      have hi_dgr : Integrable (fun y => ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁) μₙ :=
        (hm_prod _ (continuous_finsetSum _ fun (j : Fin n) _ => (hcont_dg j.succ).pow 2)).integral_prod_right
      dsimp only [μₙ]
      exact h_ih.trans (mul_le_mul_of_nonneg_left (integral_mono hi_dH hi_dgr hgrad_le) (by norm_num))
    have h_second :
        (∫ y, G y * Real.log (G y) ∂μₙ) - (∫ y, G y ∂μₙ) * Real.log (∫ y, G y ∂μₙ) ≤
          4 * ∫ y, ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ ∂μₙ := by
      let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
      have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by positivity
      have hδ_lim : Tendsto (fun k => (δ k) ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto δ atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.pow 2
      have hcomp_n : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hne_n : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1).Nonempty :=
        ⟨0, fun _ _ => by simp⟩
      obtain ⟨ymax, _, hymax⟩ := hcomp_n.exists_isMaxOn hne_n hG_cont.norm.continuousOn
      have hG_bound : ∀ᵐ y ∂μₙ, ∀ k : ℕ, ‖(G y + (δ k) ^ 2) * Real.log (G y + (δ k) ^ 2)‖ ≤
          (‖G ymax‖ + 1) * (|Real.log (‖G ymax‖ + 1)| + 1) + 1 := by
        dsimp only [μₙ]
        rw [piCubeMeasure_eq_restrict]
        dsimp only [piCubeSet]
        rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
        refine ae_of_all _ fun y hy k => ?_
        have hy_mem : y ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
          fun i _ => Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
        have hGy_nn : 0 ≤ G y := integral_nonneg fun t => sq_nonneg _
        have hGy_le : G y ≤ ‖G ymax‖ := (le_abs_self (G y)).trans (hymax hy_mem)
        have hδ_le : (δ k) ^ 2 ≤ 1 := by
          have h1 : δ k ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          nlinarith [hδ_pos k]
        set u := G y + (δ k) ^ 2
        have hu_nn : 0 ≤ u := by positivity
        have hu_le : u ≤ ‖G ymax‖ + 1 := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn]
        rcases le_total u 1 with hu1 | hu1
        · have hu_ab : u * |Real.log u| ≤ 1 := by
            rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
            · simp [← hu0]
            · rw [abs_of_nonpos (Real.log_nonpos hu_nn hu1)]
              have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
              rw [Real.log_inv] at this
              have : u * (-Real.log u) ≤ u * (u⁻¹ - 1) :=
                mul_le_mul_of_nonneg_left this hu_nn
              have hinv : u * (u⁻¹ - 1) = 1 - u := by field_simp [hu_pos.ne']
              linarith
          have : 0 ≤ (‖G ymax‖ + 1) * (|Real.log (‖G ymax‖ + 1)| + 1) := by positivity
          linarith
        · have hlog_le : |Real.log u| ≤ |Real.log (‖G ymax‖ + 1)| + 1 := by
            rw [abs_of_nonneg (Real.log_nonneg hu1)]
            have hmono := Real.log_le_log (by linarith) hu_le
            linarith [le_abs_self (Real.log (‖G ymax‖ + 1))]
          have : u * |Real.log u| ≤ (‖G ymax‖ + 1) * (|Real.log (‖G ymax‖ + 1)| + 1) :=
            mul_le_mul hu_le hlog_le (abs_nonneg _) (by positivity)
          linarith
      have htend1 : Tendsto (fun k => ∫ y, (G y + (δ k) ^ 2) * Real.log (G y + (δ k) ^ 2) ∂μₙ)
          atTop (nhds (∫ y, G y * Real.log (G y) ∂μₙ)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun _ => (‖G ymax‖ + 1) * (|Real.log (‖G ymax‖ + 1)| + 1) + 1)
          (fun k => (Real.continuous_mul_log.comp (hG_cont.add continuous_const)).aestronglyMeasurable)
          (integrable_const _) ?_ ?_
        · intro k
          filter_upwards [hG_bound] with y hy
          exact hy k
        · refine ae_of_all _ fun y => ?_
          have hlim1 : Tendsto (fun k => G y + (δ k) ^ 2) atTop (nhds (G y)) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := G y)).add hδ_lim
          exact (Real.continuous_mul_log.tendsto (G y)).comp hlim1
      have htend2 : Tendsto (fun k => (∫ y, (G y + (δ k) ^ 2) ∂μₙ) * Real.log (∫ y, (G y + (δ k) ^ 2) ∂μₙ))
          atTop (nhds ((∫ y, G y ∂μₙ) * Real.log (∫ y, G y ∂μₙ))) := by
        have hm_n : Integrable G μₙ := by
          refine Integrable.of_bound hG_cont.aestronglyMeasurable ‖G ymax‖ ?_
          dsimp only [μₙ]
          rw [piCubeMeasure_eq_restrict]
          dsimp only [piCubeSet]
          rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
          refine ae_of_all _ fun y hy => hymax fun i _ => Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
        have heq_G : ∀ k, ∫ y, (G y + (δ k) ^ 2) ∂μₙ = (∫ y, G y ∂μₙ) + (δ k) ^ 2 := by
          intro k
          rw [integral_add hm_n (integrable_const _), integral_const, probReal_univ, one_smul]
        simp_rw [heq_G]
        have hlim2 : Tendsto (fun k => (∫ y, G y ∂μₙ) + (δ k) ^ 2) atTop (nhds (∫ y, G y ∂μₙ)) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := ∫ y, G y ∂μₙ)).add hδ_lim
        exact (Real.continuous_mul_log.tendsto (∫ y, G y ∂μₙ)).comp hlim2
      exact le_of_tendsto (htend1.sub htend2)
        (Eventually.of_forall fun k => h_second_delta (δ k) (hδ_pos k))
    have hrhs_eq : 4 * ∫ y, (∑ i : Fin (n + 1), (dg y i) ^ 2) ∂(piCubeMeasure (n + 1)) =
        (4 * ∫ y, ∫ t, (dg (Fin.cons t y) 0) ^ 2 ∂μ₁ ∂μₙ) +
          (4 * ∫ y, ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ ∂μₙ) := by
      rw [h_rewrite _ hm_dg_sum]
      have hsum_fn : ∀ x : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), (dg x i) ^ 2 =
          (dg x 0) ^ 2 + ∑ j : Fin n, (dg x j.succ) ^ 2 := fun x => Fin.sum_univ_succ _
      have hi_0 : Integrable (fun y => ∫ t, (dg (Fin.cons t y) 0) ^ 2 ∂μ₁) μₙ :=
        (hm_prod _ ((hcont_dg 0).pow 2)).integral_prod_right
      have hi_rest : Integrable (fun y => ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁) μₙ :=
        (hm_prod _ (continuous_finsetSum _ fun (j : Fin n) _ => (hcont_dg j.succ).pow 2)).integral_prod_right
      have hinner : ∀ y : Fin n → ℝ,
          ∫ t, ((dg (Fin.cons t y) 0) ^ 2 + ∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ =
          (∫ t, (dg (Fin.cons t y) 0) ^ 2 ∂μ₁) +
            ∫ t, (∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) ∂μ₁ := by
        intro y
        have hc0 : Continuous (fun t => (dg (Fin.cons t y) 0) ^ 2) :=
          ((hcont_dg 0).pow 2).comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
        have hcr : Continuous (fun t => ∑ j : Fin n, (dg (Fin.cons t y) j.succ) ^ 2) :=
          continuous_finsetSum _ fun (j : Fin n) _ =>
            ((hcont_dg j.succ).pow 2).comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
        exact integral_add (hc0.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (hcr.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      simp_rw [hsum_fn, hinner]
      rw [integral_add hi_0 hi_rest]
      ring
    rw [hEnt_decomp, hrhs_eq]
    exact add_le_add h_first h_second

private lemma satisfiesLSI_cube (n : ℕ) :
    SatisfiesLSI (unifMeasure (cube n)) 4 := by
  intro f hf
  have hmp := measurePreserving_toLp_cube n
  let g : (Fin n → ℝ) → ℝ := f ∘ WithLp.toLp 2
  let dg : (Fin n → ℝ) → Fin n → ℝ := fun u i =>
    fderiv ℝ f (WithLp.toLp 2 u) (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let toLp_cont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  have hg_cont : Continuous g := hf.continuous.comp toLp_cont
  have hderiv : ∀ i : Fin n, ∀ u : Fin n → ℝ,
      HasDerivAt (fun t => g (Function.update u i t)) (dg u i) (u i) := by
    intro i u
    have hdiff : HasFDerivAt f (fderiv ℝ f (WithLp.toLp 2 u)) (WithLp.toLp 2 u) :=
      (hf.differentiable (by decide) (WithLp.toLp 2 u)).hasFDerivAt
    have hdiff_upd : HasFDerivAt f (fderiv ℝ f (WithLp.toLp 2 u))
        (WithLp.toLp 2 (Function.update u i (u i))) := by
      simpa [Function.update_eq_self] using hdiff
    have hline : HasDerivAt (fun t : ℝ => WithLp.toLp 2 (Function.update u i t))
        (WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)) (u i) := by
      have heq : (fun t : ℝ => WithLp.toLp 2 (Function.update u i t)) =
          fun t => WithLp.toLp 2 u + (t - u i) • WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        ext t j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [heq]
      have hd := ((hasDerivAt_id (u i)).sub_const (u i)).smul_const
        (WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ))
      simpa using hd.const_add (WithLp.toLp 2 u)
    exact hdiff_upd.comp_hasDerivAt (u i) hline
  have hcont_dg : ∀ i : Fin n, Continuous (fun u => dg u i) := fun i =>
    ((hf.continuous_fderiv (by decide)).clm_apply continuous_const).comp toLp_cont
  have hlsi := tensor_lsi_pi n g dg hg_cont hderiv hcont_dg
  have h1 : ∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂(unifMeasure (cube n)) =
      ∫ y, (g y) ^ 2 * Real.log ((g y) ^ 2) ∂(piCubeMeasure n) := by
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (f x) ^ 2 * Real.log ((f x) ^ 2)) :=
      Real.continuous_mul_log.comp (hf.continuous.pow 2)
    rw [← hmp.map_eq, integral_map toLp_cont.measurable.aemeasurable hc1.aestronglyMeasurable]
    rfl
  have h2 : ∫ x, (f x) ^ 2 ∂(unifMeasure (cube n)) = ∫ y, (g y) ^ 2 ∂(piCubeMeasure n) := by
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (f x) ^ 2) := hf.continuous.pow 2
    rw [← hmp.map_eq, integral_map toLp_cont.measurable.aemeasurable hc2.aestronglyMeasurable]
    rfl
  have h3 : ∫ x, (∑ i : Fin n, (fderiv ℝ f x (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) ^ 2) ∂(unifMeasure (cube n)) =
      ∫ y, (∑ i : Fin n, (dg y i) ^ 2) ∂(piCubeMeasure n) := by
    have hc3 : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ∑ i : Fin n, (fderiv ℝ f x (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) ^ 2) :=
      continuous_finsetSum _ fun i _ =>
        (((hf.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2)
    rw [← hmp.map_eq, integral_map toLp_cont.measurable.aemeasurable hc3.aestronglyMeasurable]
  change (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂(unifMeasure (cube n))) -
      (∫ x, (f x) ^ 2 ∂(unifMeasure (cube n))) *
        Real.log (∫ x, (f x) ^ 2 ∂(unifMeasure (cube n))) ≤ _
  rw [h1, h2, h3]
  exact hlsi

end Tensorization

section Counterexample

private def nEx : ℕ := 60

private noncomputable def MEx : ℝ := 1000000

private noncomputable def VEx (x : EuclideanSpace ℝ (Fin 60)) : ℝ :=
  MEx * ∑ i : Fin 59, (x i.succ - x 0) ^ 2

private lemma convex_VEx : ConvexOn ℝ (cube 60) VEx := by
  refine ⟨convex_cube 60, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [VEx, smul_eq_mul]
  have hterm : ∀ i : Fin 59,
      ((a • x + b • y) i.succ - (a • x + b • y) 0) ^ 2 ≤
        a * (x i.succ - x 0) ^ 2 + b * (y i.succ - y 0) ^ 2 := by
    intro i
    have hdiff : (a • x + b • y) i.succ - (a • x + b • y) 0 =
        a * (x i.succ - x 0) + b * (y i.succ - y 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    have hsq : 0 ≤ a * b * ((x i.succ - x 0) - (y i.succ - y 0)) ^ 2 := by positivity
    nlinarith [show a = 1 - b by linarith]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hM : 0 ≤ MEx := by unfold MEx; norm_num
  nlinarith

private lemma continuous_VEx : Continuous VEx := by
  unfold VEx
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact ((EuclideanSpace.proj i.succ).continuous.sub (EuclideanSpace.proj 0).continuous).pow 2

private lemma oneD_gauss_I_upper (x₀ : ℝ) :
    ∫ y in (0 : ℝ)..1, Real.exp (-MEx * (y - x₀) ^ 2) ≤ Real.sqrt (Real.pi / MEx) := by
  have hM : 0 < MEx := by unfold MEx; norm_num
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hle : ∫ y in Set.Ioc (0 : ℝ) 1, Real.exp (-MEx * (y - x₀) ^ 2) ≤
      ∫ y : ℝ, Real.exp (-MEx * (y - x₀) ^ 2) :=
    setIntegral_le_integral ((integrable_exp_neg_mul_sq hM).comp_sub_right x₀)
      (ae_of_all _ fun y => (Real.exp_pos _).le)
  have heq : ∫ y : ℝ, Real.exp (-MEx * (y - x₀) ^ 2) = Real.sqrt (Real.pi / MEx) := by
    rw [integral_sub_right_eq_self (fun y => Real.exp (-MEx * y ^ 2)) x₀,
      integral_gaussian MEx]
  exact hle.trans_eq heq

private lemma oneD_gauss_I_lower (x₀ : ℝ) (hx0 : 1 / 100 ≤ x₀) (hx1 : x₀ ≤ 99 / 100) :
    (99999 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx) ≤
      ∫ y in (0 : ℝ)..1, Real.exp (-MEx * (y - x₀) ^ 2) := by
  have hM : 0 < MEx := by unfold MEx; norm_num
  have hc : Continuous (fun y : ℝ => Real.exp (-MEx * (y - x₀) ^ 2)) := by fun_prop
  have hmono : ∫ y in (x₀ - 1 / 100)..(x₀ + 1 / 100), Real.exp (-MEx * (y - x₀) ^ 2) ≤
      ∫ y in (0 : ℝ)..1, Real.exp (-MEx * (y - x₀) ^ 2) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun y => (Real.exp_pos _).le) (hc.intervalIntegrable 0 1)
  have hshift : ∫ y in (x₀ - 1 / 100)..(x₀ + 1 / 100), Real.exp (-MEx * (y - x₀) ^ 2) =
      ∫ t in (-1 / 100 : ℝ)..(1 / 100), Real.exp (-MEx * t ^ 2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => Real.exp (-MEx * t ^ 2)) x₀]
    ring_nf
  have hfull : ∫ t : ℝ, Real.exp (-MEx * t ^ 2) = Real.sqrt (Real.pi / MEx) := integral_gaussian MEx
  have hi : Integrable (fun t : ℝ => Real.exp (-MEx * t ^ 2)) volume := integrable_exp_neg_mul_sq hM
  have htail : ∫ t in Set.Ioi (1 / 100 : ℝ), Real.exp (-MEx * t ^ 2) ≤
      (50 / MEx) * Real.exp (-100) := by
    have hbd : ∀ R : ℝ, 1 / 100 ≤ R →
        ∫ t in (1 / 100 : ℝ)..R, Real.exp (-MEx * t ^ 2) ≤ (50 / MEx) * Real.exp (-100) := by
      intro R hR
      have hc0 : Continuous (fun t : ℝ => Real.exp (-MEx * t ^ 2)) := by fun_prop
      have hc1 : Continuous (fun t : ℝ => (100 * t) * Real.exp (-MEx * t ^ 2)) := by fun_prop
      have h1 : ∫ t in (1 / 100 : ℝ)..R, Real.exp (-MEx * t ^ 2) ≤
          ∫ t in (1 / 100 : ℝ)..R, (100 * t) * Real.exp (-MEx * t ^ 2) := by
        refine intervalIntegral.integral_mono_on hR (hc0.intervalIntegrable _ _)
          (hc1.intervalIntegrable _ _) fun t ht => ?_
        have ht1 : 1 ≤ 100 * t := by linarith [ht.1]
        have hexp_pos : 0 ≤ Real.exp (-MEx * t ^ 2) := (Real.exp_pos _).le
        nlinarith
      have h2 : ∫ t in (1 / 100 : ℝ)..R, (100 * t) * Real.exp (-MEx * t ^ 2) =
          (50 / MEx) * Real.exp (-100) - (50 / MEx) * Real.exp (-MEx * R ^ 2) := by
        have hd : ∀ t ∈ Set.uIcc (1 / 100 : ℝ) R,
            HasDerivAt (fun s => -(50 / MEx) * Real.exp (-MEx * s ^ 2))
              ((100 * t) * Real.exp (-MEx * t ^ 2)) t := by
          intro t _
          have hpow : HasDerivAt (fun s : ℝ => -MEx * s ^ 2) (-2 * MEx * t) t := by
            have hd0 := ((hasDerivAt_pow 2 t).const_mul (-MEx))
            exact hd0.congr_deriv (by norm_num; ring)
          have hexp := hpow.exp.const_mul (-(50 / MEx))
          exact hexp.congr_deriv (by field_simp [hM.ne']; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable _ _)
        rw [hftc]
        have h100 : -MEx * (1 / 100 : ℝ) ^ 2 = -100 := by unfold MEx; norm_num
        rw [h100]
        ring
      have h3 : 0 ≤ (50 / MEx) * Real.exp (-MEx * R ^ 2) := by positivity
      linarith
    have hlim := intervalIntegral_tendsto_integral_Ioi (a := (1 / 100 : ℝ)) (b := fun R : ℝ => R)
      (hi.integrableOn) tendsto_id
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (1 / 100 : ℝ)] with R hR
    exact hbd R hR
  have hneg_tail : ∫ t in Set.Iic (-1 / 100 : ℝ), Real.exp (-MEx * t ^ 2) =
      ∫ t in Set.Ioi (1 / 100 : ℝ), Real.exp (-MEx * t ^ 2) := by
    have hmp_neg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hpre : Neg.neg ⁻¹' Set.Ici (1 / 100 : ℝ) = Set.Iic (-1 / 100 : ℝ) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
    have hmp_r := hmp_neg.restrict_preimage (measurableSet_Ici : MeasurableSet (Set.Ici (1 / 100 : ℝ)))
    rw [hpre] at hmp_r
    rw [← integral_Ici_eq_integral_Ioi, ← hmp_r.map_eq,
      integral_map measurable_neg.aemeasurable
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-MEx * t ^ 2)).aestronglyMeasurable]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    simp
  have hsplit : (∫ t : ℝ, Real.exp (-MEx * t ^ 2)) =
      (∫ t in (-1 / 100 : ℝ)..(1 / 100), Real.exp (-MEx * t ^ 2)) +
      ((∫ t in Set.Iic (-1 / 100 : ℝ), Real.exp (-MEx * t ^ 2)) +
        ∫ t in Set.Ioi (1 / 100 : ℝ), Real.exp (-MEx * t ^ 2)) := by
    have h1 := integral_add_compl (s := Set.Ioc (-1 / 100 : ℝ) (1 / 100)) measurableSet_Ioc hi
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 100 : ℝ) ≤ 1 / 100)] at h1
    have hcompl : (Set.Ioc (-1 / 100 : ℝ) (1 / 100))ᶜ =
        Set.Iic (-1 / 100 : ℝ) ∪ Set.Ioi (1 / 100 : ℝ) := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      constructor
      · intro h; by_cases hle : t ≤ -1 / 100
        · exact Or.inl hle
        · exact Or.inr (lt_of_not_ge fun hle2 => h ⟨lt_of_not_ge hle, hle2⟩)
      · rintro (h | h) ⟨h1', h2'⟩ <;> linarith
    have hdisj : Disjoint (Set.Iic (-1 / 100 : ℝ)) (Set.Ioi (1 / 100 : ℝ)) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; linarith [Set.mem_Iic.mp ht1, Set.mem_Ioi.mp ht2]
    rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hi.integrableOn hi.integrableOn] at h1
    exact h1.symm
  have htail_num : 2 * ((50 / MEx) * Real.exp (-100)) ≤
      (1 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx) := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp100 : (2 : ℝ) ^ (100 : ℕ) < Real.exp 100 := by
      have hp : (2 : ℝ) ^ (100 : ℕ) < (Real.exp 1) ^ (100 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      rwa [← Real.exp_nat_mul, mul_one] at hp
    have hexp_neg : Real.exp (-100) < ((2 : ℝ) ^ (100 : ℕ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by positivity) hexp100
    have hpi : (1 / 1000 : ℝ) ≤ Real.sqrt (Real.pi / MEx) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : (1 / 1000 : ℝ) ^ 2 ≤ Real.pi / MEx := by
        unfold MEx; linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
      exact Real.sqrt_le_sqrt hsq
    have hnum : 2 * ((50 / MEx) * ((2 : ℝ) ^ (100 : ℕ))⁻¹) ≤ (1 / 100000 : ℝ) * (1 / 1000) := by
      unfold MEx; norm_num
    have h1 : 2 * ((50 / MEx) * Real.exp (-100)) ≤ 2 * ((50 / MEx) * ((2 : ℝ) ^ (100 : ℕ))⁻¹) := by
      gcongr
    have h2 : (1 / 100000 : ℝ) * (1 / 1000) ≤ (1 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx) := by
      gcongr
    linarith
  linarith

private lemma oneD_gauss_sq_upper (x₀ : ℝ) :
    ∫ y in (0 : ℝ)..1, (y - x₀) ^ 2 * Real.exp (-MEx * (y - x₀) ^ 2) ≤
      (3 / MEx) * Real.sqrt (Real.pi / MEx) := by
  have hM : 0 < MEx := by unfold MEx; norm_num
  have hpw : ∀ y : ℝ,
      (y - x₀) ^ 2 * Real.exp (-MEx * (y - x₀) ^ 2) ≤
        (2 / MEx) * Real.exp (-(MEx / 2) * (y - x₀) ^ 2) := by
    intro y
    let u := (MEx / 2) * (y - x₀) ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos _
    have hu1 : u * Real.exp (-u) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hu_exp hexp_pos.le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hsq : (y - x₀) ^ 2 * Real.exp (-MEx * (y - x₀) ^ 2) =
        ((2 / MEx) * Real.exp (-u)) * (u * Real.exp (-u)) := by
      have hexp_eq : Real.exp (-MEx * (y - x₀) ^ 2) = Real.exp (-u) * Real.exp (-u) := by
        rw [← Real.exp_add]
        congr 1
        simp only [u]
        ring
      rw [hexp_eq]
      simp only [u]
      field_simp [hM.ne']
    rw [hsq]
    have hpref : 0 ≤ (2 / MEx) * Real.exp (-u) := by positivity
    simpa [u] using mul_le_mul_of_nonneg_left hu1 hpref
  have hc_l : Continuous (fun y : ℝ => (y - x₀) ^ 2 * Real.exp (-MEx * (y - x₀) ^ 2)) := by fun_prop
  have hc_r : Continuous (fun y : ℝ => (2 / MEx) * Real.exp (-(MEx / 2) * (y - x₀) ^ 2)) := by fun_prop
  have h1 : ∫ y in (0 : ℝ)..1, (y - x₀) ^ 2 * Real.exp (-MEx * (y - x₀) ^ 2) ≤
      ∫ y in (0 : ℝ)..1, (2 / MEx) * Real.exp (-(MEx / 2) * (y - x₀) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hc_l.intervalIntegrable 0 1)
      (hc_r.intervalIntegrable 0 1) fun y _ => hpw y
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at h1 ⊢
  have h2 : ∫ y in Set.Ioc (0 : ℝ) 1, (2 / MEx) * Real.exp (-(MEx / 2) * (y - x₀) ^ 2) ≤
      ∫ y : ℝ, (2 / MEx) * Real.exp (-(MEx / 2) * (y - x₀) ^ 2) :=
    setIntegral_le_integral (((integrable_exp_neg_mul_sq (by positivity : 0 < MEx / 2)).comp_sub_right x₀).const_mul _)
      (ae_of_all _ fun y => by positivity)
  have h3 : ∫ y : ℝ, (2 / MEx) * Real.exp (-(MEx / 2) * (y - x₀) ^ 2) =
      (2 / MEx) * Real.sqrt (Real.pi / (MEx / 2)) := by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun y => Real.exp (-(MEx / 2) * y ^ 2)) x₀,
      integral_gaussian (MEx / 2)]
  have h4 : (2 / MEx) * Real.sqrt (Real.pi / (MEx / 2)) ≤ (3 / MEx) * Real.sqrt (Real.pi / MEx) := by
    have hsplit_r : Real.pi / (MEx / 2) = 2 * (Real.pi / MEx) := by ring
    rw [hsplit_r, Real.sqrt_mul (by norm_num)]
    have h2s : 2 * Real.sqrt 2 ≤ 3 := by
      have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hpi_nn : 0 ≤ Real.sqrt (Real.pi / MEx) := Real.sqrt_nonneg _
    calc (2 / MEx) * (Real.sqrt 2 * Real.sqrt (Real.pi / MEx))
        = (2 * Real.sqrt 2 / MEx) * Real.sqrt (Real.pi / MEx) := by ring
      _ ≤ (3 / MEx) * Real.sqrt (Real.pi / MEx) := by gcongr
  linarith

private lemma integral_piCube_prod : ∀ (m : ℕ) (f : Fin m → ℝ → ℝ),
    (∀ i, Continuous (f i)) →
    ∫ y, (∏ i : Fin m, f i (y i)) ∂(piCubeMeasure m) = ∏ i : Fin m, ∫ t in (0 : ℝ)..1, f i t := by
  intro m
  induction m with
  | zero =>
    intro f _
    have h1 : (fun _ : Fin 0 → ℝ => ∏ i : Fin 0, f i ((0 : Fin 0 → ℝ) i)) = fun _ => 1 := by
      ext; simp
    simp [piCubeMeasure]
  | succ m ih =>
    intro f hf
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let μₘ : Measure (Fin m → ℝ) := piCubeMeasure m
    let μ_prod : Measure (ℝ × (Fin m → ℝ)) := μ₁.prod μₘ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    have hmp : MeasurePreserving e (piCubeMeasure (m + 1)) μ_prod :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
    have hmp_symm : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
        μ_prod (piCubeMeasure (m + 1)) := by
      have heinv : (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = ⇑e.symm := by
        ext p i
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.insertNthEquiv]
      rw [heinv]
      exact hmp.symm
    have hcons_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hm_f0 : Integrable (fun t : ℝ => f 0 t) μ₁ :=
      (hf 0).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hm_rest : Integrable (fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)) μₘ := by
      have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hne : (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, fun _ _ => by simp⟩
      have hc : Continuous (fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)) :=
        continuous_finsetProd _ fun j _ => (hf j.succ).comp (continuous_apply j)
      obtain ⟨xmax, _, hxmax⟩ := hcomp.exists_isMaxOn hne hc.norm.continuousOn
      refine Integrable.of_bound hc.aestronglyMeasurable ‖∏ j : Fin m, f j.succ (xmax j)‖ ?_
      dsimp only [μₘ]
      rw [piCubeMeasure_eq_restrict]
      dsimp only [piCubeSet]
      rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
      refine ae_of_all _ fun y hy => hxmax fun i _ => Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))
    have hprod_fn : (fun p : ℝ × (Fin m → ℝ) => ∏ i : Fin (m + 1), f i (Fin.cons (α := fun _ => ℝ) p.1 p.2 i)) =
        fun p => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
      ext p; exact Fin.prod_univ_succ _
    have hc_prod : Continuous (fun y : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), f i (y i)) :=
      continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
    rw [← hmp_symm.map_eq, integral_map hcons_cont.measurable.aemeasurable hc_prod.aestronglyMeasurable]
    rw [hprod_fn, integral_prod_mul (f 0) (fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)),
      integral_Ioo_zero_one, ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma measurePreserving_flip (m : ℕ) :
    MeasurePreserving (fun u : Fin m → ℝ => fun i => 1 - u i) (piCubeMeasure m) (piCubeMeasure m) := by
  induction m with
  | zero =>
    rw [show (fun u : Fin 0 → ℝ => fun i => 1 - u i) = id from
      funext fun u => funext fun i => Fin.elim0 i]
    exact MeasurePreserving.id _
  | succ m ih =>
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let μₘ : Measure (Fin m → ℝ) := piCubeMeasure m
    let μ_prod : Measure (ℝ × (Fin m → ℝ)) := μ₁.prod μₘ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    have hmp : MeasurePreserving e (piCubeMeasure (m + 1)) μ_prod :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
    have hmp_symm : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
        μ_prod (piCubeMeasure (m + 1)) := by
      have heinv : (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = ⇑e.symm := by
        ext p i
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.insertNthEquiv]
      rw [heinv]
      exact hmp.symm
    have hflip1 : MeasurePreserving (fun t : ℝ => 1 - t) μ₁ μ₁ := by
      have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))
      have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
      rwa [hpre] at h1
    have hprod_flip := hflip1.prod ih
    have hcomp : (fun u : Fin (m + 1) → ℝ => fun i => 1 - u i) =
        (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) ∘
          (Prod.map (fun t => 1 - t) (fun y j => 1 - y j)) ∘ ⇑e := by
      ext u i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e]
      · simp [e, Fin.tail]
    rw [hcomp]
    exact hmp_symm.comp (hprod_flip.comp hmp)

private lemma logConcave_integral_eq (f : EuclideanSpace ℝ (Fin 60) → ℝ) (_hf : Continuous f) :
    let μ := unifMeasure (cube 60)
    let Z := ∫ x, Real.exp (-VEx x) ∂μ
    0 < Z ∧
      ∫ x, f x ∂(logConcaveMeasure (cube 60) VEx) =
        Z⁻¹ * ∫ x, f x * Real.exp (-VEx x) ∂μ := by
  intro μ Z
  have hmp := measurePreserving_toLp_cube 60
  have hcomp_exp : Continuous (fun x => Real.exp (-VEx x)) := Real.continuous_exp.comp continuous_VEx.neg
  have hm_pi : ∀ h_fn : EuclideanSpace ℝ (Fin 60) → ℝ, Continuous h_fn → Integrable h_fn μ := by
    intro h_fn hc
    have hc_u : Continuous (fun u : Fin 60 → ℝ => h_fn (WithLp.toLp 2 u)) :=
      hc.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hne : (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, fun _ _ => by simp⟩
    obtain ⟨xmax, _, hxmax⟩ := hcomp.exists_isMaxOn hne hc_u.norm.continuousOn
    rw [← hmp.integrable_comp hc.aestronglyMeasurable]
    refine Integrable.of_bound hc_u.aestronglyMeasurable ‖h_fn (WithLp.toLp 2 xmax)‖ ?_
    rw [piCubeMeasure_eq_restrict]
    dsimp only [piCubeSet]
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    refine ae_of_all _ fun u hu => hxmax fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
  have hV_nonneg : ∀ x, 0 ≤ VEx x := fun x => by
    unfold VEx MEx
    positivity
  have hZ_pos : 0 < Z := by
    have h_bdd : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ cube 60, m ≤ Real.exp (-VEx x) := by
      refine ⟨Real.exp (-60 * MEx), Real.exp_pos _, fun x hx => ?_⟩
      apply Real.exp_le_exp.mpr
      have hle : VEx x ≤ 60 * MEx := by
        unfold VEx
        have hsum : ∑ i : Fin 59, (x i.succ - x 0) ^ 2 ≤ 60 := by
          have h1 : ∀ i : Fin 59, (x i.succ - x 0) ^ 2 ≤ 1 := fun i => by
            have hxi := hx i.succ
            have hx0 := hx 0
            simp only [Set.mem_Ioo] at hxi hx0
            have hd : |x i.succ - x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith [abs_nonneg (x i.succ - x 0)]
          calc ∑ i : Fin 59, (x i.succ - x 0) ^ 2 ≤ ∑ _i : Fin 59, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ => h1 i
            _ = 59 := by simp
            _ ≤ 60 := by norm_num
        have hM : 0 ≤ MEx := by unfold MEx; norm_num
        nlinarith
      linarith
    obtain ⟨m, hm_pos, hm_le⟩ := h_bdd
    have hsupp : ∀ᵐ x ∂μ, m ≤ Real.exp (-VEx x) := by
      dsimp only [μ]
      rw [unifMeasure_cube_eq, ae_restrict_iff' (isOpen_cube 60).measurableSet]
      exact ae_of_all _ hm_le
    have hprob : IsProbabilityMeasure μ := by
      dsimp only [μ]
      rw [unifMeasure_cube_eq]
      exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_cube]⟩
    have h1 : m = ∫ _ : EuclideanSpace ℝ (Fin 60), m ∂μ := by
      simp [integral_const]
    have h2 : ∫ _ : EuclideanSpace ℝ (Fin 60), m ∂μ ≤ Z :=
      integral_mono_ae (integrable_const m) (hm_pi _ hcomp_exp) hsupp
    linarith
  refine ⟨hZ_pos, ?_⟩
  change ∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-VEx x) / Z))) = _
  have hc_dens : Continuous (fun x => ENNReal.ofReal (Real.exp (-VEx x) / Z)) :=
    ENNReal.continuous_ofReal.comp (hcomp_exp.div_const Z)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hc_dens.aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (ENNReal.ofReal (Real.exp (-VEx x) / Z)).toReal • f x) =
      fun x => Z⁻¹ * (f x * Real.exp (-VEx x)) := by
    ext x
    have hnn : 0 ≤ Real.exp (-VEx x) / Z := div_nonneg (Real.exp_pos _).le hZ_pos.le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]

private noncomputable def I_slice (x₀ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, Real.exp (-MEx * (y - x₀) ^ 2)

private lemma continuous_I_slice : Continuous I_slice := by
  rw [continuous_iff_seqContinuous]
  intro u x₀ hu
  have hc : Continuous (fun p : ℝ × ℝ => Real.exp (-MEx * (p.1 - p.2) ^ 2)) := by fun_prop
  change Tendsto (fun k => ∫ y in (0 : ℝ)..1, Real.exp (-MEx * (y - u k) ^ 2)) atTop
    (nhds (∫ y in (0 : ℝ)..1, Real.exp (-MEx * (y - x₀) ^ 2)))
  simp_rw [← integral_Ioo_zero_one]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (by fun_prop : Continuous fun y => Real.exp (-MEx * (y - u k) ^ 2)).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · intro k
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hM : 0 ≤ MEx := by unfold MEx; norm_num
    nlinarith [sq_nonneg (y - u k)]
  · refine ae_of_all _ fun y => ?_
    have hc_y : Continuous (fun x => Real.exp (-MEx * (y - x) ^ 2)) := by fun_prop
    exact (hc_y.tendsto x₀).comp hu

private lemma Z_bounds :
    let Z := ∫ x, Real.exp (-VEx x) ∂(unifMeasure (cube 60))
    (9 / 10 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 ≤ Z ∧
      Z ≤ (Real.sqrt (Real.pi / MEx)) ^ 59 := by
  intro Z
  have hmp := measurePreserving_toLp_cube 60
  have hcomp_exp : Continuous (fun x => Real.exp (-VEx x)) := Real.continuous_exp.comp continuous_VEx.neg
  let toLp_m : Measurable (WithLp.toLp 2 : (Fin 60 → ℝ) → EuclideanSpace ℝ (Fin 60)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous.measurable
  have hZ_pi : Z = ∫ u, Real.exp (-VEx (WithLp.toLp 2 u)) ∂(piCubeMeasure 60) := by
    dsimp only [Z]
    rw [← hmp.map_eq, integral_map toLp_m.aemeasurable hcomp_exp.aestronglyMeasurable]
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ₅₉ : Measure (Fin 59 → ℝ) := piCubeMeasure 59
  let μ_prod : Measure (ℝ × (Fin 59 → ℝ)) := μ₁.prod μ₅₉
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 60 => ℝ) 0)
  have hmp60 : MeasurePreserving e (piCubeMeasure 60) μ_prod :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 60 => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
  have hmp_symm : MeasurePreserving (fun p : ℝ × (Fin 59 → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
      μ_prod (piCubeMeasure 60) := by
    have heinv : (fun p : ℝ × (Fin 59 → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = ⇑e.symm := by
      ext p i
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.insertNthEquiv]
    rw [heinv]
    exact hmp60.symm
  have hcons_cont : Continuous (fun p : ℝ × (Fin 59 → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
    rw [continuous_pi_iff]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have hZ_slice : Z = ∫ x₀ in (0 : ℝ)..1, (I_slice x₀) ^ 59 := by
    have hc_u : Continuous (fun u : Fin 60 → ℝ => Real.exp (-VEx (WithLp.toLp 2 u))) :=
      hcomp_exp.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous
    rw [hZ_pi, ← hmp_symm.map_eq, integral_map hcons_cont.measurable.aemeasurable hc_u.aestronglyMeasurable]
    dsimp only [Function.comp_def]
    have hV_prod : (fun p : ℝ × (Fin 59 → ℝ) => Real.exp (-VEx (WithLp.toLp 2 (Fin.cons p.1 p.2)))) =
        fun p => ∏ i : Fin 59, Real.exp (-MEx * (p.2 i - p.1) ^ 2) := by
      ext p
      have hV_eq : -VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) p.1 p.2)) =
          ∑ i : Fin 59, -MEx * (p.2 i - p.1) ^ 2 := by
        simp only [VEx, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hV_eq, Real.exp_sum]
    have hi_prod : Integrable (fun p : ℝ × (Fin 59 → ℝ) =>
        ∏ i : Fin 59, Real.exp (-MEx * (p.2 i - p.1) ^ 2)) μ_prod := by
      have hc : Continuous (fun p : ℝ × (Fin 59 → ℝ) =>
          ∏ i : Fin 59, Real.exp (-MEx * (p.2 i - p.1) ^ 2)) :=
        continuous_finsetProd _ fun i _ => by fun_prop
      refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
      refine Finset.prod_le_one (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
      rw [Real.exp_le_one_iff]
      have hM : 0 ≤ MEx := by unfold MEx; norm_num
      nlinarith [sq_nonneg (p.2 i - p.1)]
    rw [hV_prod, integral_prod _ hi_prod]
    have hinner : ∀ x₀ : ℝ,
        ∫ y, (∏ i : Fin 59, Real.exp (-MEx * (y i - x₀) ^ 2)) ∂μ₅₉ = (I_slice x₀) ^ 59 := by
      intro x₀
      rw [integral_piCube_prod 59 (fun _ t => Real.exp (-MEx * (t - x₀) ^ 2)) (fun _ => by fun_prop)]
      dsimp only [I_slice]
      rw [Finset.prod_const, Finset.card_fin]
    dsimp only [μ₁]
    simp_rw [hinner]
    rw [← integral_Ioo_zero_one]
  rw [hZ_slice]
  have hs_nn : 0 ≤ Real.sqrt (Real.pi / MEx) := Real.sqrt_nonneg _
  have hI_nn : ∀ x₀, 0 ≤ I_slice x₀ := fun x₀ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  have hc_pow : Continuous (fun x₀ => (I_slice x₀) ^ 59) := continuous_I_slice.pow 59
  constructor
  · have h_mid : ∫ x₀ in (1 / 100 : ℝ)..(99 / 100), (I_slice x₀) ^ 59 ≤
        ∫ x₀ in (0 : ℝ)..1, (I_slice x₀) ^ 59 :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        (ae_of_all _ fun x₀ => pow_nonneg (hI_nn x₀) 59) (hc_pow.intervalIntegrable 0 1)
    have h_low_pw : ∀ x₀ ∈ Set.Icc (1 / 100 : ℝ) (99 / 100),
        (999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 ≤ (I_slice x₀) ^ 59 := by
      intro x₀ hx₀
      have h1 := oneD_gauss_I_lower x₀ hx₀.1 hx₀.2
      have h2 : ((99999 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx)) ^ 59 ≤ (I_slice x₀) ^ 59 :=
        pow_le_pow_left₀ (by positivity) h1 59
      have hpow_num : (999 / 1000 : ℝ) ≤ (99999 / 100000 : ℝ) ^ 59 := by norm_num
      have h3 : (999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 ≤
          (99999 / 100000 : ℝ) ^ 59 * (Real.sqrt (Real.pi / MEx)) ^ 59 :=
        mul_le_mul_of_nonneg_right hpow_num (pow_nonneg hs_nn 59)
      have h4 : ((99999 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx)) ^ 59 =
          (99999 / 100000 : ℝ) ^ 59 * (Real.sqrt (Real.pi / MEx)) ^ 59 := by ring
      linarith
    have h_int_low : ∫ _ in (1 / 100 : ℝ)..(99 / 100),
        (999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 ≤
        ∫ x₀ in (1 / 100 : ℝ)..(99 / 100), (I_slice x₀) ^ 59 :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hc_pow.intervalIntegrable _ _) h_low_pw
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_int_low
    have h_num : (9 / 10 : ℝ) ≤ (99 / 100 - 1 / 100) * (999 / 1000) := by norm_num
    have h_num2 : (9 / 10 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 ≤
        (99 / 100 - 1 / 100 : ℝ) * ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59) := by
      nlinarith [pow_nonneg hs_nn 59]
    linarith
  · have h_up_pw : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
        (I_slice x₀) ^ 59 ≤ (Real.sqrt (Real.pi / MEx)) ^ 59 := fun x₀ _ =>
      pow_le_pow_left₀ (hI_nn x₀) (oneD_gauss_I_upper x₀) 59
    have h1 := intervalIntegral.integral_mono_on zero_le_one (hc_pow.intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume)) h_up_pw
    simpa [intervalIntegral.integral_const] using h1

private lemma ae_mem_cube_nu :
    ∀ᵐ x ∂(logConcaveMeasure (cube 60) VEx), x ∈ cube 60 := by
  have hmu : ∀ᵐ x ∂(unifMeasure (cube 60)), x ∈ cube 60 := by
    rw [unifMeasure_cube_eq, ae_restrict_iff' (isOpen_cube 60).measurableSet]
    exact ae_of_all _ fun _ hx => hx
  exact withDensity_absolutelyContinuous _ _ hmu

private lemma isProbabilityMeasure_nu :
    IsProbabilityMeasure (logConcaveMeasure (cube 60) VEx) := by
  let μ := unifMeasure (cube 60)
  let Z := ∫ x, Real.exp (-VEx x) ∂μ
  have hZ_pos : 0 < Z := (logConcave_integral_eq (fun _ => 1) continuous_const).1
  have hmp := measurePreserving_toLp_cube 60
  have hcomp_exp : Continuous (fun x => Real.exp (-VEx x)) := Real.continuous_exp.comp continuous_VEx.neg
  have hm_exp : Integrable (fun x => Real.exp (-VEx x)) μ := by
    have hc_u : Continuous (fun u : Fin 60 → ℝ => Real.exp (-VEx (WithLp.toLp 2 u))) :=
      hcomp_exp.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hne : (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, fun _ _ => by simp⟩
    obtain ⟨xmax, _, hxmax⟩ := hcomp.exists_isMaxOn hne hc_u.norm.continuousOn
    rw [← hmp.integrable_comp hcomp_exp.aestronglyMeasurable]
    refine Integrable.of_bound hc_u.aestronglyMeasurable ‖Real.exp (-VEx (WithLp.toLp 2 xmax))‖ ?_
    rw [piCubeMeasure_eq_restrict]
    dsimp only [piCubeSet]
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    refine ae_of_all _ fun u hu => hxmax fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
  constructor
  change (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-VEx x) / Z))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint_eq : (∫⁻ x, ENNReal.ofReal (Real.exp (-VEx x) / Z) ∂μ) =
      ENNReal.ofReal (∫ x, Real.exp (-VEx x) / Z ∂μ) := by
    refine (ofReal_integral_eq_lintegral_ofReal (hm_exp.div_const Z) ?_).symm
    exact ae_of_all _ fun x => div_nonneg (Real.exp_pos _).le hZ_pos.le
  rw [hint_eq, integral_div, show Z / Z = 1 from div_self hZ_pos.ne', ENNReal.ofReal_one]

private lemma integrable_nu (h : EuclideanSpace ℝ (Fin 60) → ℝ) (hc : Continuous h) :
    Integrable h (logConcaveMeasure (cube 60) VEx) := by
  have := isProbabilityMeasure_nu
  have hc_u : Continuous (fun u : Fin 60 → ℝ => h (WithLp.toLp 2 u)) :=
    hc.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, fun _ _ => by simp⟩
  obtain ⟨xmax, _, hxmax⟩ := hcomp.exists_isMaxOn hne hc_u.norm.continuousOn
  refine Integrable.of_bound hc.aestronglyMeasurable ‖h (WithLp.toLp 2 xmax)‖ ?_
  filter_upwards [ae_mem_cube_nu] with x hx
  have hx_mem : (fun i : Fin 60 => x i) ∈ Set.pi Set.univ (fun _ : Fin 60 => Set.Icc (0 : ℝ) 1) :=
    fun i _ => Set.Ioo_subset_Icc_self (hx i)
  have heq : WithLp.toLp 2 (fun i : Fin 60 => x i) = x := by ext i; rfl
  have hbd : ‖h (WithLp.toLp 2 (fun i : Fin 60 => x i))‖ ≤ ‖h (WithLp.toLp 2 xmax)‖ := hxmax hx_mem
  rwa [heq] at hbd

private lemma piCube_slice_integral (g : EuclideanSpace ℝ (Fin 60) → ℝ) (hg : Continuous g) :
    ∫ x, g x ∂(unifMeasure (cube 60)) =
      ∫ x₀ in (0 : ℝ)..1, ∫ y, g (WithLp.toLp 2 (Fin.cons x₀ y)) ∂(piCubeMeasure 59) := by
  have hmp := measurePreserving_toLp_cube 60
  let toLp_m : Measurable (WithLp.toLp 2 : (Fin 60 → ℝ) → EuclideanSpace ℝ (Fin 60)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous.measurable
  rw [← hmp.map_eq, integral_map toLp_m.aemeasurable hg.aestronglyMeasurable]
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ₅₉ : Measure (Fin 59 → ℝ) := piCubeMeasure 59
  let μ_prod : Measure (ℝ × (Fin 59 → ℝ)) := μ₁.prod μ₅₉
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 60 => ℝ) 0)
  have hmp60 : MeasurePreserving e (piCubeMeasure 60) μ_prod :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 60 => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
  have hmp_symm : MeasurePreserving (fun p : ℝ × (Fin 59 → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
      μ_prod (piCubeMeasure 60) := by
    have heinv : (fun p : ℝ × (Fin 59 → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) = ⇑e.symm := by
      ext p i
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.insertNthEquiv]
    rw [heinv]
    exact hmp60.symm
  have hcons_cont : Continuous (fun p : ℝ × (Fin 59 → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
    rw [continuous_pi_iff]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have hc_u : Continuous (fun u : Fin 60 → ℝ => g (WithLp.toLp 2 u)) :=
    hg.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous
  have hi_prod : Integrable (fun p : ℝ × (Fin 59 → ℝ) => g (WithLp.toLp 2 (Fin.cons p.1 p.2))) μ_prod := by
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hne : (Set.pi Set.univ fun _ : Fin 60 => Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, fun _ _ => by simp⟩
    obtain ⟨xmax, _, hxmax⟩ := hcomp.exists_isMaxOn hne hc_u.norm.continuousOn
    refine (hmp_symm.integrable_comp hc_u.aestronglyMeasurable).mpr ?_
    refine Integrable.of_bound hc_u.aestronglyMeasurable ‖g (WithLp.toLp 2 xmax)‖ ?_
    rw [piCubeMeasure_eq_restrict]
    dsimp only [piCubeSet]
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    refine ae_of_all _ fun u hu => hxmax fun i _ => Set.Ioo_subset_Icc_self (hu i (Set.mem_univ i))
  rw [← hmp_symm.map_eq, integral_map hcons_cont.measurable.aemeasurable hc_u.aestronglyMeasurable,
    integral_prod _ hi_prod, ← integral_Ioo_zero_one]

private lemma x0_sq_lower :
    (78 / 1000 : ℝ) ≤ ∫ x, (x 0 - 1 / 2) ^ 2 ∂(logConcaveMeasure (cube 60) VEx) := by
  have hc_fn : Continuous (fun x : EuclideanSpace ℝ (Fin 60) => (x 0 - 1 / 2) ^ 2) :=
    ((EuclideanSpace.proj 0).continuous.sub continuous_const).pow 2
  have hcomp_exp : Continuous (fun x => Real.exp (-VEx x)) := Real.continuous_exp.comp continuous_VEx.neg
  obtain ⟨hZ_pos, hlog_eq⟩ := logConcave_integral_eq _ hc_fn
  set Z := ∫ x, Real.exp (-VEx x) ∂(unifMeasure (cube 60))
  have hZ_up := Z_bounds.2
  have hc_prod : Continuous (fun x : EuclideanSpace ℝ (Fin 60) => (x 0 - 1 / 2) ^ 2 * Real.exp (-VEx x)) :=
    hc_fn.mul hcomp_exp
  rw [hlog_eq, piCube_slice_integral _ hc_prod]
  have hinner : ∀ x₀ : ℝ,
      ∫ y, (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0 - 1 / 2) ^ 2 *
        Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) ∂(piCubeMeasure 59) =
        (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 := by
    intro x₀
    have hV_eq : ∀ y : Fin 59 → ℝ,
        (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0 - 1 / 2) ^ 2 *
          Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) =
        (x₀ - 1 / 2) ^ 2 * ∏ i : Fin 59, Real.exp (-MEx * (y i - x₀) ^ 2) := by
      intro y
      congr 1
      have harg : -VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y)) =
          ∑ i : Fin 59, -MEx * (y i - x₀) ^ 2 := by
        simp only [VEx, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [harg, Real.exp_sum]
    simp_rw [hV_eq, integral_const_mul]
    congr 1
    rw [integral_piCube_prod 59 (fun _ t => Real.exp (-MEx * (t - x₀) ^ 2)) (fun _ => by fun_prop)]
    dsimp only [I_slice]
    rw [Finset.prod_const, Finset.card_fin]
  simp_rw [hinner]
  have hI_nn : ∀ x₀, 0 ≤ I_slice x₀ := fun x₀ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
  have hc_slice : Continuous (fun x₀ : ℝ => (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59) :=
    ((continuous_id.sub continuous_const).pow 2).mul (continuous_I_slice.pow 59)
  have h_mid : ∫ x₀ in (1 / 100 : ℝ)..(99 / 100), (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 ≤
      ∫ x₀ in (0 : ℝ)..1, (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (ae_of_all _ fun x₀ => mul_nonneg (sq_nonneg _) (pow_nonneg (hI_nn x₀) 59))
      (hc_slice.intervalIntegrable 0 1)
  have hs_nn : 0 ≤ Real.sqrt (Real.pi / MEx) := Real.sqrt_nonneg _
  have h_low_pw : ∀ x₀ ∈ Set.Icc (1 / 100 : ℝ) (99 / 100),
      ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59) * (x₀ - 1 / 2) ^ 2 ≤
        (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 := by
    intro x₀ hx₀
    have h1 := oneD_gauss_I_lower x₀ hx₀.1 hx₀.2
    have h2 : ((99999 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx)) ^ 59 ≤ (I_slice x₀) ^ 59 :=
      pow_le_pow_left₀ (by positivity) h1 59
    have hpow_num : (999 / 1000 : ℝ) ≤ (99999 / 100000 : ℝ) ^ 59 := by norm_num
    have h3 : (999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 ≤ (I_slice x₀) ^ 59 := by
      have h4 := mul_le_mul_of_nonneg_right hpow_num (pow_nonneg hs_nn 59)
      have h5 : ((99999 / 100000 : ℝ) * Real.sqrt (Real.pi / MEx)) ^ 59 =
          (99999 / 100000 : ℝ) ^ 59 * (Real.sqrt (Real.pi / MEx)) ^ 59 := by ring
      linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h_int_low :
      ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59) *
        ∫ x₀ in (1 / 100 : ℝ)..(99 / 100), (x₀ - 1 / 2) ^ 2 ≤
      ∫ x₀ in (1 / 100 : ℝ)..(99 / 100), (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 := by
    rw [← intervalIntegral.integral_const_mul]
    have hc_l : Continuous (fun x₀ : ℝ => ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59) * (x₀ - 1 / 2) ^ 2) :=
      continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
    exact intervalIntegral.integral_mono_on (by norm_num : (1 / 100 : ℝ) ≤ 99 / 100)
      (hc_l.intervalIntegrable (1 / 100) (99 / 100))
      (hc_slice.intervalIntegrable (1 / 100) (99 / 100)) h_low_pw
  have h_poly : ∫ x₀ in (1 / 100 : ℝ)..(99 / 100), (x₀ - 1 / 2) ^ 2 = (235298 / 3000000 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (1 / 100 : ℝ) (99 / 100),
        HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * (s - 1 / 2) ^ 3) ((t - 1 / 2) ^ 2) t := by
      intro t _
      have hd0 := (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 3).const_mul (1 / 3 : ℝ)
      exact hd0.congr_deriv (by norm_num; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable (1 / 100) (99 / 100))
    rw [hftc]
    norm_num
  rw [h_poly] at h_int_low
  have hs_pos : 0 < (Real.sqrt (Real.pi / MEx)) ^ 59 := by
    have hM : 0 < MEx := by unfold MEx; norm_num
    exact pow_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hM)) 59
  have h_zinv : ((Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ ≤ Z⁻¹ :=
    (inv_le_inv₀ hs_pos hZ_pos).mpr hZ_up
  have h_prod1 : (999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 * (235298 / 3000000 : ℝ) ≤
      ∫ x₀ in (0 : ℝ)..1, (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 := h_int_low.trans h_mid
  have h_prod2 : ((Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ *
      ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 * (235298 / 3000000 : ℝ)) ≤
      Z⁻¹ * ∫ x₀ in (0 : ℝ)..1, (x₀ - 1 / 2) ^ 2 * (I_slice x₀) ^ 59 :=
    mul_le_mul h_zinv h_prod1 (by positivity) (inv_nonneg.mpr hZ_pos.le)
  have h_cancel : ((Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ *
      ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 * (235298 / 3000000 : ℝ)) =
      (999 / 1000 : ℝ) * (235298 / 3000000 : ℝ) := by
    calc ((Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ *
          ((999 / 1000 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59 * (235298 / 3000000 : ℝ))
        = (999 / 1000 : ℝ) * (((Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ * (Real.sqrt (Real.pi / MEx)) ^ 59) *
            (235298 / 3000000 : ℝ) := by ring
      _ = (999 / 1000 : ℝ) * (235298 / 3000000 : ℝ) := by
          rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
  rw [h_cancel] at h_prod2
  have h_num : (78 / 1000 : ℝ) ≤ (999 / 1000 : ℝ) * (235298 / 3000000 : ℝ) := by norm_num
  linarith

private lemma coord_diff_sq_upper (k : Fin 59) :
    ∫ x, (x k.succ - x 0) ^ 2 ∂(logConcaveMeasure (cube 60) VEx) ≤ (4 / 1000000 : ℝ) := by
  have hc_fn : Continuous (fun x : EuclideanSpace ℝ (Fin 60) => (x k.succ - x 0) ^ 2) :=
    ((EuclideanSpace.proj k.succ).continuous.sub (EuclideanSpace.proj 0).continuous).pow 2
  have hcomp_exp : Continuous (fun x => Real.exp (-VEx x)) := Real.continuous_exp.comp continuous_VEx.neg
  obtain ⟨hZ_pos, hlog_eq⟩ := logConcave_integral_eq _ hc_fn
  set Z := ∫ x, Real.exp (-VEx x) ∂(unifMeasure (cube 60))
  have hZ_low := Z_bounds.1
  have hc_prod : Continuous (fun x : EuclideanSpace ℝ (Fin 60) => (x k.succ - x 0) ^ 2 * Real.exp (-VEx x)) :=
    hc_fn.mul hcomp_exp
  rw [hlog_eq, piCube_slice_integral _ hc_prod]
  have hinner_le : ∀ x₀ : ℝ,
      ∫ y, (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) k.succ -
        WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0) ^ 2 *
        Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) ∂(piCubeMeasure 59) ≤
        (3 / MEx) * (Real.sqrt (Real.pi / MEx)) ^ 59 := by
    intro x₀
    let fk : Fin 59 → ℝ → ℝ := Function.update
      (fun _ t => Real.exp (-MEx * (t - x₀) ^ 2)) k
      (fun t => (t - x₀) ^ 2 * Real.exp (-MEx * (t - x₀) ^ 2))
    have hfk_cont : ∀ i : Fin 59, Continuous (fk i) := fun i => by
      by_cases hi : i = k
      · subst hi; simp only [fk, Function.update_self]; fun_prop
      · simp only [fk, Function.update_of_ne hi]; fun_prop
    have hprod_eq : ∀ y : Fin 59 → ℝ,
        (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) k.succ -
          WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0) ^ 2 *
          Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) =
          ∏ i : Fin 59, fk i (y i) := by
      intro y
      have harg : -VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y)) =
          ∑ i : Fin 59, -MEx * (y i - x₀) ^ 2 := by
        simp only [VEx, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [harg, Real.exp_sum]
      have hprod_split : ∏ i : Fin 59, fk i (y i) =
          fk k (y k) * ∏ i ∈ Finset.univ.erase k, fk i (y i) :=
        (Finset.mul_prod_erase Finset.univ (fun i => fk i (y i)) (Finset.mem_univ k)).symm
      have hexp_split : ∏ i : Fin 59, Real.exp (-MEx * (y i - x₀) ^ 2) =
          Real.exp (-MEx * (y k - x₀) ^ 2) *
            ∏ i ∈ Finset.univ.erase k, Real.exp (-MEx * (y i - x₀) ^ 2) :=
        (Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-MEx * (y i - x₀) ^ 2))
          (Finset.mem_univ k)).symm
      have hrest : ∏ i ∈ Finset.univ.erase k, fk i (y i) =
          ∏ i ∈ Finset.univ.erase k, Real.exp (-MEx * (y i - x₀) ^ 2) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [fk, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod_split, hexp_split, hrest]
      simp only [fk, Function.update_self, Fin.cons_succ, Fin.cons_zero]
      ring
    simp_rw [hprod_eq]
    rw [integral_piCube_prod 59 fk hfk_cont]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ∫ t in (0 : ℝ)..1, fk i t) (Finset.mem_univ k)]
    have hfkk : ∫ t in (0 : ℝ)..1, fk k t =
        ∫ t in (0 : ℝ)..1, (t - x₀) ^ 2 * Real.exp (-MEx * (t - x₀) ^ 2) := by
      simp [fk]
    have hfki : ∀ i ∈ Finset.univ.erase k, ∫ t in (0 : ℝ)..1, fk i t = I_slice x₀ := by
      intro i hi
      simp [fk, Function.update_of_ne (Finset.ne_of_mem_erase hi), I_slice]
    rw [hfkk, Finset.prod_congr rfl hfki, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_fin]
    have hM : 0 < MEx := by unfold MEx; norm_num
    have h1 := oneD_gauss_sq_upper x₀
    have h2 : (I_slice x₀) ^ (59 - 1) ≤ (Real.sqrt (Real.pi / MEx)) ^ (59 - 1) := by
      refine pow_le_pow_left₀ ?_ (oneD_gauss_I_upper x₀) _
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le
    have h3 : 0 ≤ ∫ t in (0 : ℝ)..1, (t - x₀) ^ 2 * Real.exp (-MEx * (t - x₀) ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have h4 : 0 ≤ (Real.sqrt (Real.pi / MEx)) ^ (59 - 1) := pow_nonneg (Real.sqrt_nonneg _) _
    have hmul := mul_le_mul h1 h2 (pow_nonneg (intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => (Real.exp_pos _).le) _) (by positivity)
    calc (∫ t in (0 : ℝ)..1, (t - x₀) ^ 2 * Real.exp (-MEx * (t - x₀) ^ 2)) * (I_slice x₀) ^ (59 - 1)
        ≤ (3 / MEx) * Real.sqrt (Real.pi / MEx) * (Real.sqrt (Real.pi / MEx)) ^ (59 - 1) := hmul
      _ = (3 / MEx) * (Real.sqrt (Real.pi / MEx)) ^ 59 := by
          rw [mul_assoc, ← pow_succ']
  have hc_out : Continuous (fun x₀ : ℝ =>
      ∫ y, (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) k.succ -
        WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0) ^ 2 *
        Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) ∂(piCubeMeasure 59)) := by
    rw [continuous_iff_seqContinuous]
    intro u x₀ hu
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hcons_u : Continuous (fun y : Fin 59 → ℝ =>
          WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous.comp
          (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)
      have hc_n : Continuous (fun y : Fin 59 → ℝ =>
          (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y) k.succ -
            WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y) 0) ^ 2 *
            Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y)))) :=
        (((EuclideanSpace.proj k.succ).continuous.comp hcons_u).sub
          ((EuclideanSpace.proj 0).continuous.comp hcons_u)).pow 2 |>.mul
          (Real.continuous_exp.comp (continuous_VEx.neg.comp hcons_u))
      exact hc_n.aestronglyMeasurable
    · intro n
      rw [piCubeMeasure_eq_restrict]
      dsimp only [piCubeSet]
      rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
      refine ae_of_all _ fun y _ => ?_
      have harg_le : MEx * (y k - u n) ^ 2 ≤ VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y)) := by
        have hsum_eq : VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y)) =
            MEx * ∑ i : Fin 59, (y i - u n) ^ 2 := by
          simp only [VEx, Fin.cons_succ, Fin.cons_zero]
        rw [hsum_eq, Finset.mul_sum]
        exact Finset.single_le_sum (f := fun i : Fin 59 => MEx * (y i - u n) ^ 2)
          (fun i _ => by unfold MEx; positivity) (Finset.mem_univ k)
      have hexp_le : Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y))) ≤
          Real.exp (-(MEx * (y k - u n) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      have hu_exp : MEx * (y k - u n) ^ 2 * Real.exp (-(MEx * (y k - u n) ^ 2)) ≤ 1 := by
        have h1 : MEx * (y k - u n) ^ 2 ≤ Real.exp (MEx * (y k - u n) ^ 2) := by
          linarith [Real.add_one_le_exp (MEx * (y k - u n) ^ 2)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(MEx * (y k - u n) ^ 2))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have hsq_nn : 0 ≤ (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y) k.succ -
          WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y) 0) ^ 2 := sq_nonneg _
      have hsq_eq : (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y) k.succ -
          WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y) 0) ^ 2 = (y k - u n) ^ 2 := by simp
      rw [Real.norm_of_nonneg (mul_nonneg hsq_nn (Real.exp_pos _).le), hsq_eq]
      have hM1 : (1 : ℝ) ≤ MEx := by unfold MEx; norm_num
      have h_mul : (y k - u n) ^ 2 * Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (u n) y))) ≤
          (y k - u n) ^ 2 * Real.exp (-(MEx * (y k - u n) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      have h_mul2 : (y k - u n) ^ 2 * Real.exp (-(MEx * (y k - u n) ^ 2)) ≤
          MEx * (y k - u n) ^ 2 * Real.exp (-(MEx * (y k - u n) ^ 2)) := by
        have hp : 0 ≤ (y k - u n) ^ 2 * Real.exp (-(MEx * (y k - u n) ^ 2)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hM1 hp]
      linarith
    · refine ae_of_all _ fun y => ?_
      have hc_y : Continuous (fun x₀ : ℝ =>
          (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) k.succ -
            WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0) ^ 2 *
            Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y)))) := by
        have hcons_x : Continuous (fun x₀ : ℝ => Fin.cons (α := fun _ => ℝ) x₀ y) := by
          rw [continuous_pi_iff]
          intro i
          refine Fin.cases continuous_id (fun _ => continuous_const) i
        have htoLp_x : Continuous (fun x₀ : ℝ => WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y)) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous.comp hcons_x
        exact (((EuclideanSpace.proj k.succ).continuous.comp htoLp_x).sub
          ((EuclideanSpace.proj 0).continuous.comp htoLp_x)).pow 2 |>.mul
          (Real.continuous_exp.comp (continuous_VEx.neg.comp htoLp_x))
      exact (hc_y.tendsto x₀).comp hu
  have h_int_up : ∫ x₀ in (0 : ℝ)..1,
      ∫ y, (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) k.succ -
        WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0) ^ 2 *
        Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) ∂(piCubeMeasure 59) ≤
      (3 / MEx) * (Real.sqrt (Real.pi / MEx)) ^ 59 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one (hc_out.intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume)) fun x₀ _ => hinner_le x₀
    simpa [intervalIntegral.integral_const] using h1
  have hM : 0 < MEx := by unfold MEx; norm_num
  have hs_pos : 0 < (Real.sqrt (Real.pi / MEx)) ^ 59 :=
    pow_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hM)) 59
  have hZ_inv : Z⁻¹ ≤ ((9 / 10 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ :=
    (inv_le_inv₀ hZ_pos (by positivity)).mpr hZ_low
  have h_int_nn : 0 ≤ ∫ x₀ in (0 : ℝ)..1,
      ∫ y, (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) k.succ -
        WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y) 0) ^ 2 *
        Real.exp (-VEx (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) x₀ y))) ∂(piCubeMeasure 59) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => integral_nonneg fun _ => by positivity
  have h_prod := mul_le_mul hZ_inv h_int_up h_int_nn (by positivity)
  have h_num : ((9 / 10 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ *
      ((3 / MEx) * (Real.sqrt (Real.pi / MEx)) ^ 59) ≤ 4 / 1000000 := by
    have h_eq : ((9 / 10 : ℝ) * (Real.sqrt (Real.pi / MEx)) ^ 59)⁻¹ *
        ((3 / MEx) * (Real.sqrt (Real.pi / MEx)) ^ 59) = (10 / 3 : ℝ) / MEx := by
      field_simp [hs_pos.ne', hM.ne']
      ring
    rw [h_eq]
    unfold MEx
    norm_num
  linarith

private noncomputable def gEx (x : EuclideanSpace ℝ (Fin 60)) : ℝ :=
  (∑ i : Fin 60, x i) / 60 - 1 / 2

private noncomputable def REx (x : EuclideanSpace ℝ (Fin 60)) : ℝ :=
  (∑ k : Fin 59, (x k.succ - x 0)) / 60

private lemma continuous_gEx : Continuous gEx := by
  unfold gEx
  exact ((continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous).div_const 60).sub
    continuous_const

private lemma continuous_REx : Continuous REx := by
  unfold REx
  exact (continuous_finsetSum _ fun k _ =>
    (EuclideanSpace.proj k.succ).continuous.sub (EuclideanSpace.proj 0).continuous).div_const 60

private lemma gEx_decomp (x : EuclideanSpace ℝ (Fin 60)) :
    gEx x = (x 0 - 1 / 2) + REx x := by
  unfold gEx REx
  rw [Fin.sum_univ_succ]
  have h60 : ∑ i : Fin 59, x i.succ = (∑ i : Fin 59, (x i.succ - x 0)) + 59 * x 0 := by
    simp [Finset.sum_sub_distrib]
  rw [h60]
  ring

private lemma gEx_sq_lower :
    (76 / 1000 : ℝ) ≤ ∫ x, (gEx x) ^ 2 ∂(logConcaveMeasure (cube 60) VEx) := by
  let ν := logConcaveMeasure (cube 60) VEx
  have := isProbabilityMeasure_nu
  have hR_sq_pw : ∀ x : EuclideanSpace ℝ (Fin 60),
      (REx x) ^ 2 ≤ (59 / 3600 : ℝ) * ∑ k : Fin 59, (x k.succ - x 0) ^ 2 := by
    intro x
    unfold REx
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 59)))
      (f := fun k => x k.succ - x 0)
    simp only [Finset.card_fin] at hcs
    rw [div_pow]
    have h60sq : (60 : ℝ) ^ 2 = 3600 := by norm_num
    have h59 : ((59 : ℕ) : ℝ) = 59 := by norm_num
    rw [h60sq]
    rw [h59] at hcs
    linarith
  have hR_sq_int : ∫ x, (REx x) ^ 2 ∂ν ≤ (4 / 1000000 : ℝ) := by
    have hi_l : Integrable (fun x => (REx x) ^ 2) ν := integrable_nu _ (continuous_REx.pow 2)
    have hi_r : Integrable (fun x => (59 / 3600 : ℝ) * ∑ k : Fin 59, (x k.succ - x 0) ^ 2) ν :=
      integrable_nu _ (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        ((EuclideanSpace.proj k.succ).continuous.sub (EuclideanSpace.proj 0).continuous).pow 2))
    have hmono : ∫ x, (REx x) ^ 2 ∂ν ≤
        ∫ x, (59 / 3600 : ℝ) * ∑ k : Fin 59, (x k.succ - x 0) ^ 2 ∂ν :=
      integral_mono hi_l hi_r hR_sq_pw
    have hsum_int : ∫ x, (59 / 3600 : ℝ) * ∑ k : Fin 59, (x k.succ - x 0) ^ 2 ∂ν =
        (59 / 3600 : ℝ) * ∑ k : Fin 59, ∫ x, (x k.succ - x 0) ^ 2 ∂ν := by
      rw [integral_const_mul]
      congr 1
      refine integral_finsetSum _ fun k _ => integrable_nu _
        (((EuclideanSpace.proj k.succ).continuous.sub (EuclideanSpace.proj 0).continuous).pow 2)
    have hsum_le : ∑ k : Fin 59, ∫ x, (x k.succ - x 0) ^ 2 ∂ν ≤ ∑ _k : Fin 59, (4 / 1000000 : ℝ) :=
      Finset.sum_le_sum fun k _ => coord_diff_sq_upper k
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
    linarith
  have hR_abs_int : ∫ x, |REx x| ∂ν ≤ (2 / 1000 : ℝ) := by
    have hpw : ∀ x : EuclideanSpace ℝ (Fin 60), |REx x| ≤ (1 / 1000 : ℝ) + 250 * (REx x) ^ 2 := by
      intro x
      have hsq : (|REx x| - 1 / 500 : ℝ) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |REx x| ^ 2 = (REx x) ^ 2 := sq_abs _
      nlinarith
    have hi_l : Integrable (fun x => |REx x|) ν := integrable_nu _ continuous_REx.abs
    have hi_1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 60) => (1 / 1000 : ℝ)) ν := integrable_const _
    have hi_2 : Integrable (fun x => 250 * (REx x) ^ 2) ν := (integrable_nu _ (continuous_REx.pow 2)).const_mul 250
    have hi_r : Integrable (fun x => (1 / 1000 : ℝ) + 250 * (REx x) ^ 2) ν := hi_1.add hi_2
    have hmono := integral_mono hi_l hi_r hpw
    rw [integral_add hi_1 hi_2, integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
    linarith
  have h_ae : ∀ᵐ x ∂ν, (x 0 - 1 / 2) ^ 2 - |REx x| ≤ (gEx x) ^ 2 := by
    filter_upwards [ae_mem_cube_nu] with x hx
    have hx0 := hx 0
    simp only [Set.mem_Ioo] at hx0
    have h2 : 2 * |x 0 - 1 / 2| ≤ 1 := by
      have : |x 0 - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hprod : |2 * (x 0 - 1 / 2) * REx x| ≤ |REx x| := by
      rw [abs_mul]
      calc |2 * (x 0 - 1 / 2)| * |REx x|
          = (2 * |x 0 - 1 / 2|) * |REx x| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 1 * |REx x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ = |REx x| := one_mul _
    have hlow : -|REx x| ≤ 2 * (x 0 - 1 / 2) * REx x := neg_le_of_abs_le hprod
    rw [gEx_decomp]
    nlinarith [sq_nonneg (REx x)]
  have hi_x0 : Integrable (fun x : EuclideanSpace ℝ (Fin 60) => (x 0 - 1 / 2) ^ 2) ν :=
    integrable_nu _ (((EuclideanSpace.proj 0).continuous.sub continuous_const).pow 2)
  have hi_absR : Integrable (fun x => |REx x|) ν := integrable_nu _ continuous_REx.abs
  have hi_diff : Integrable (fun x : EuclideanSpace ℝ (Fin 60) => (x 0 - 1 / 2) ^ 2 - |REx x|) ν :=
    hi_x0.sub hi_absR
  have hi_g2 : Integrable (fun x => (gEx x) ^ 2) ν := integrable_nu _ (continuous_gEx.pow 2)
  have hmono := integral_mono_ae hi_diff hi_g2 h_ae
  change ∫ x, ((x 0 - 1 / 2) ^ 2 - |REx x|) ∂ν ≤ ∫ x, (gEx x) ^ 2 ∂ν at hmono
  rw [integral_sub hi_x0 hi_absR] at hmono
  have hx0_low := x0_sq_lower
  linarith

private lemma gEx_odd_zero (k : ℕ) (hk : k = 1 ∨ k = 3) :
    ∫ x, (gEx x) ^ k ∂(logConcaveMeasure (cube 60) VEx) = 0 := by
  have hc_gk : Continuous (fun x : EuclideanSpace ℝ (Fin 60) => (gEx x) ^ k) := continuous_gEx.pow k
  have hcomp_exp : Continuous (fun x => Real.exp (-VEx x)) := Real.continuous_exp.comp continuous_VEx.neg
  obtain ⟨_, hlog_eq⟩ := logConcave_integral_eq _ hc_gk
  rw [hlog_eq]
  have hmp := measurePreserving_toLp_cube 60
  let toLp_m : Measurable (WithLp.toLp 2 : (Fin 60 → ℝ) → EuclideanSpace ℝ (Fin 60)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous.measurable
  have hc_prod : Continuous (fun x : EuclideanSpace ℝ (Fin 60) => (gEx x) ^ k * Real.exp (-VEx x)) :=
    hc_gk.mul hcomp_exp
  have h_int_eq : ∫ x, (gEx x) ^ k * Real.exp (-VEx x) ∂(unifMeasure (cube 60)) =
      ∫ u, (gEx (WithLp.toLp 2 u)) ^ k * Real.exp (-VEx (WithLp.toLp 2 u)) ∂(piCubeMeasure 60) := by
    rw [← hmp.map_eq, integral_map toLp_m.aemeasurable hc_prod.aestronglyMeasurable]
  rw [h_int_eq]
  let flip : (Fin 60 → ℝ) → (Fin 60 → ℝ) := fun u i => 1 - u i
  have hflip_mp := measurePreserving_flip 60
  have hflip_meas : Measurable flip :=
    measurable_pi_lambda _ fun i => measurable_const.sub (continuous_apply i).measurable
  have hc_u : Continuous (fun u : Fin 60 → ℝ =>
      (gEx (WithLp.toLp 2 u)) ^ k * Real.exp (-VEx (WithLp.toLp 2 u))) :=
    hc_prod.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 60 => ℝ)).symm.continuous
  have h_neg : ∫ u, (gEx (WithLp.toLp 2 u)) ^ k * Real.exp (-VEx (WithLp.toLp 2 u)) ∂(piCubeMeasure 60) =
      ∫ u, -((gEx (WithLp.toLp 2 u)) ^ k * Real.exp (-VEx (WithLp.toLp 2 u))) ∂(piCubeMeasure 60) := by
    conv_lhs => rw [← hflip_mp.map_eq, integral_map hflip_meas.aemeasurable hc_u.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hg_flip : gEx (WithLp.toLp 2 (flip u)) = -gEx (WithLp.toLp 2 u) := by
      simp only [gEx, flip, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    have hV_flip : VEx (WithLp.toLp 2 (flip u)) = VEx (WithLp.toLp 2 u) := by
      simp only [VEx, flip]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only
    rw [hg_flip, hV_flip]
    rcases hk with rfl | rfl <;> ring
  rw [integral_neg] at h_neg
  have h0 : ∫ u, (gEx (WithLp.toLp 2 u)) ^ k * Real.exp (-VEx (WithLp.toLp 2 u)) ∂(piCubeMeasure 60) = 0 := by
    linarith
  rw [h0, mul_zero]

private noncomputable def fEx (x : EuclideanSpace ℝ (Fin 60)) : ℝ :=
  1 + (1 / 10 : ℝ) * gEx x

private noncomputable def LEx : EuclideanSpace ℝ (Fin 60) →L[ℝ] ℝ :=
  (1 / 600 : ℝ) • ∑ i : Fin 60, EuclideanSpace.proj i

private lemma fEx_eq_const_add_LEx (x : EuclideanSpace ℝ (Fin 60)) :
    fEx x = (19 / 20 : ℝ) + LEx x := by
  simp only [fEx, gEx, LEx, smul_apply, sum_apply, smul_eq_mul]
  have hsum : (∑ i : Fin 60, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 60) → ℝ) x) =
      ∑ i : Fin 60, x i := rfl
  rw [hsum]
  ring

private lemma contDiff_fEx : ContDiff ℝ 1 fEx := by
  have heq : fEx = fun x => (19 / 20 : ℝ) + LEx x := funext fEx_eq_const_add_LEx
  rw [heq]
  exact contDiff_const.add LEx.contDiff

private lemma fderiv_fEx_single (x : EuclideanSpace ℝ (Fin 60)) (i : Fin 60) :
    fderiv ℝ fEx x (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = 1 / 600 := by
  have hfderiv : fderiv ℝ fEx x = LEx := by
    have heq : fEx = fun y => (19 / 20 : ℝ) + LEx y := funext fEx_eq_const_add_LEx
    rw [heq]
    exact ((hasFDerivAt_const (19 / 20 : ℝ) x).add LEx.hasFDerivAt).congr_fderiv
      (by simp) |>.fderiv
  rw [hfderiv]
  simp only [LEx, smul_apply, sum_apply, smul_eq_mul]
  have hsum : (∑ j : Fin 60, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 60) → ℝ)
      (WithLp.toLp 2 (Pi.single i (1 : ℝ)))) = ∑ j : Fin 60, Pi.single i (1 : ℝ) j := rfl
  rw [hsum, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

private lemma fEx_dirichlet_eq :
    (4 : ℝ) * ∫ x, (∑ i : Fin 60, (fderiv ℝ fEx x (WithLp.toLp 2 (Pi.single i 1))) ^ 2)
      ∂(logConcaveMeasure (cube 60) VEx) = 1 / 1500 := by
  have := isProbabilityMeasure_nu
  have hconst : (fun x : EuclideanSpace ℝ (Fin 60) =>
      ∑ i : Fin 60, (fderiv ℝ fEx x (WithLp.toLp 2 (Pi.single i 1))) ^ 2) = fun _ => (1 / 6000 : ℝ) := by
    ext x
    simp_rw [fderiv_fEx_single]
    norm_num
  rw [hconst, integral_const, probReal_univ, smul_eq_mul]
  norm_num

private lemma fEx_entropy_lower :
    (684 / 500000 : ℝ) ≤ entropy (logConcaveMeasure (cube 60) VEx) (fun x => (fEx x) ^ 2) := by
  let ν := logConcaveMeasure (cube 60) VEx
  have := isProbabilityMeasure_nu
  have hc_f : Continuous fEx := contDiff_fEx.continuous
  have hc_f2 : Continuous (fun x => (fEx x) ^ 2) := hc_f.pow 2
  have hc_f2log : Continuous (fun x => (fEx x) ^ 2 * Real.log ((fEx x) ^ 2)) :=
    Real.continuous_mul_log.comp hc_f2
  have hi_f2 : Integrable (fun x => (fEx x) ^ 2) ν := integrable_nu _ hc_f2
  have hi_f2log : Integrable (fun x => (fEx x) ^ 2 * Real.log ((fEx x) ^ 2)) ν :=
    integrable_nu _ hc_f2log
  have hi_g1 : Integrable gEx ν := integrable_nu _ continuous_gEx
  have hi_g2 : Integrable (fun x => (gEx x) ^ 2) ν := integrable_nu _ (continuous_gEx.pow 2)
  have hi_g3 : Integrable (fun x => (gEx x) ^ 3) ν := integrable_nu _ (continuous_gEx.pow 3)
  have hg1_zero : ∫ x, gEx x ∂ν = 0 := by
    simpa only [pow_one] using gEx_odd_zero 1 (Or.inl rfl)
  let m : ℝ := ∫ x, (fEx x) ^ 2 ∂ν
  have hm_eq : m = 1 + (1 / 100 : ℝ) * ∫ x, (gEx x) ^ 2 ∂ν := by
    have hfun : (fun x => (fEx x) ^ 2) = fun x => 1 + (1 / 5 : ℝ) * gEx x + (1 / 100 : ℝ) * (gEx x) ^ 2 := by
      ext x; simp only [fEx]; ring
    have hi_a : Integrable (fun _ : EuclideanSpace ℝ (Fin 60) => (1 : ℝ)) ν := integrable_const _
    have hi_b : Integrable (fun x => (1 / 5 : ℝ) * gEx x) ν := hi_g1.const_mul _
    have hi_c : Integrable (fun x => (1 / 100 : ℝ) * (gEx x) ^ 2) ν := hi_g2.const_mul _
    have hi_ab : Integrable (fun x => (1 : ℝ) + (1 / 5 : ℝ) * gEx x) ν := hi_a.add hi_b
    change ∫ x, (fEx x) ^ 2 ∂ν = _
    rw [hfun, integral_add hi_ab hi_c, integral_add hi_a hi_b, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hg1_zero]
    ring
  have hf2_range : ∀ᵐ x ∂ν, (9 / 10 : ℝ) ≤ (fEx x) ^ 2 ∧ (fEx x) ^ 2 ≤ 111 / 100 := by
    filter_upwards [ae_mem_cube_nu] with x hx
    have hg_bd : |gEx x| ≤ 1 / 2 := by
      have hsum0 : (0 : ℝ) < ∑ i : Fin 60, x i :=
        Finset.sum_pos (fun i _ => (hx i).1) ⟨0, Finset.mem_univ 0⟩
      have hsum1 : ∑ i : Fin 60, x i < 60 := by
        calc ∑ i : Fin 60, x i < ∑ _i : Fin 60, (1 : ℝ) :=
              Finset.sum_lt_sum (fun i _ => (hx i).2.le) ⟨0, Finset.mem_univ 0, (hx 0).2⟩
          _ = 60 := by simp
      simp only [gEx, abs_le]
      constructor <;> linarith
    have hf_lo : (19 / 20 : ℝ) ≤ fEx x := by
      simp only [fEx]; linarith [(abs_le.mp hg_bd).1]
    have hf_hi : fEx x ≤ 21 / 20 := by
      simp only [fEx]; linarith [(abs_le.mp hg_bd).2]
    constructor <;> nlinarith
  have hm_range : (9 / 10 : ℝ) ≤ m ∧ m ≤ 111 / 100 := by
    constructor
    · have h1 := integral_mono_ae (integrable_const (9 / 10 : ℝ)) hi_f2 (hf2_range.mono fun _ h => h.1)
      simpa [integral_const] using h1
    · have h2 := integral_mono_ae hi_f2 (integrable_const (111 / 100 : ℝ)) (hf2_range.mono fun _ h => h.2)
      simpa [integral_const] using h2
  have hEnt_eq : entropy ν (fun x => (fEx x) ^ 2) =
      ∫ x, ((fEx x) ^ 2 * Real.log ((fEx x) ^ 2) - m * Real.log m -
        (Real.log m + 1) * ((fEx x) ^ 2 - m)) ∂ν := by
    change (∫ x, (fEx x) ^ 2 * Real.log ((fEx x) ^ 2) ∂ν) - m * Real.log m = _
    have hi_c1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 60) => m * Real.log m) ν := integrable_const _
    have hi_sub1 : Integrable (fun x => (fEx x) ^ 2 * Real.log ((fEx x) ^ 2) - m * Real.log m) ν :=
      hi_f2log.sub hi_c1
    have hi_sub2 : Integrable (fun x => (Real.log m + 1) * ((fEx x) ^ 2 - m)) ν :=
      (hi_f2.sub (integrable_const m)).const_mul _
    rw [integral_sub hi_sub1 hi_sub2, integral_sub hi_f2log hi_c1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hi_f2 (integrable_const _), integral_const, probReal_univ, one_smul]
    change (∫ x, (fEx x) ^ 2 * Real.log ((fEx x) ^ 2) ∂ν) - m * Real.log m =
      (∫ x, (fEx x) ^ 2 * Real.log ((fEx x) ^ 2) ∂ν) - m * Real.log m - (Real.log m + 1) * (m - m)
    ring
  have h_ae_ent : ∀ᵐ x ∂ν, (9 / 20 : ℝ) * ((fEx x) ^ 2 - m) ^ 2 ≤
      (fEx x) ^ 2 * Real.log ((fEx x) ^ 2) - m * Real.log m - (Real.log m + 1) * ((fEx x) ^ 2 - m) := by
    filter_upwards [hf2_range] with x hx
    exact u_log_u_lower ((fEx x) ^ 2) m hx.1 hx.2 hm_range.1 hm_range.2
  have h_int_ent : (9 / 20 : ℝ) * ∫ x, ((fEx x) ^ 2 - m) ^ 2 ∂ν ≤ entropy ν (fun x => (fEx x) ^ 2) := by
    rw [hEnt_eq, ← integral_const_mul]
    have hi_r : Integrable (fun x => (fEx x) ^ 2 * Real.log ((fEx x) ^ 2) - m * Real.log m -
        (Real.log m + 1) * ((fEx x) ^ 2 - m)) ν :=
      (hi_f2log.sub (integrable_const _)).sub ((hi_f2.sub (integrable_const m)).const_mul _)
    have hi_l : Integrable (fun x => (9 / 20 : ℝ) * ((fEx x) ^ 2 - m) ^ 2) ν :=
      ((hc_f2.sub continuous_const).pow 2).const_mul _ |> integrable_nu _
    exact integral_mono_ae hi_l hi_r h_ae_ent
  let G2 := ∫ x, (gEx x) ^ 2 ∂ν
  have h_var_low : (1 / 25 : ℝ) * G2 ≤ ∫ x, ((fEx x) ^ 2 - m) ^ 2 ∂ν := by
    have hpw : ∀ x, (1 / 25 : ℝ) * (gEx x) ^ 2 +
        (1 / 250 : ℝ) * ((gEx x) ^ 3 - G2 * gEx x) ≤ ((fEx x) ^ 2 - m) ^ 2 := by
      intro x
      have hdiff : (fEx x) ^ 2 - m = (1 / 5 : ℝ) * gEx x + (1 / 100 : ℝ) * ((gEx x) ^ 2 - G2) := by
        simp only [fEx, hm_eq]
        change (1 + 1 / 10 * gEx x) ^ 2 - (1 + 1 / 100 * G2) = _
        ring
      rw [hdiff]
      nlinarith [sq_nonneg ((1 / 100 : ℝ) * ((gEx x) ^ 2 - G2))]
    have hi_lhs1 : Integrable (fun x => (1 / 25 : ℝ) * (gEx x) ^ 2) ν := hi_g2.const_mul _
    have hi_lhs2 : Integrable (fun x => (1 / 250 : ℝ) * ((gEx x) ^ 3 - G2 * gEx x)) ν :=
      (hi_g3.sub (hi_g1.const_mul G2)).const_mul _
    have hi_lhs : Integrable (fun x => (1 / 25 : ℝ) * (gEx x) ^ 2 +
        (1 / 250 : ℝ) * ((gEx x) ^ 3 - G2 * gEx x)) ν := hi_lhs1.add hi_lhs2
    have hi_rhs : Integrable (fun x => ((fEx x) ^ 2 - m) ^ 2) ν :=
      integrable_nu _ ((hc_f2.sub continuous_const).pow 2)
    have hmono := integral_mono hi_lhs hi_rhs hpw
    rw [integral_add hi_lhs1 hi_lhs2, integral_const_mul, integral_const_mul,
      integral_sub hi_g3 (hi_g1.const_mul G2), integral_const_mul,
      gEx_odd_zero 3 (Or.inr rfl), hg1_zero] at hmono
    linarith
  have hG2_low : (76 / 1000 : ℝ) ≤ G2 := gEx_sq_lower
  nlinarith

end Counterexample

end OMA.P_mo_449903

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449903.main) := by
  intro hmain
  have hlsi := hmain 60 (OMA.P_mo_449903.cube 60) (by norm_num)
    (OMA.P_mo_449903.isOpen_cube 60) (OMA.P_mo_449903.convex_cube 60)
    (OMA.P_mo_449903.isBounded_cube 60) (OMA.P_mo_449903.nonempty_cube 60)
    OMA.P_mo_449903.VEx OMA.P_mo_449903.convex_VEx
    OMA.P_mo_449903.continuous_VEx.continuousOn
    4 (by norm_num) (OMA.P_mo_449903.satisfiesLSI_cube 60)
    OMA.P_mo_449903.fEx OMA.P_mo_449903.contDiff_fEx
  have h_ent := OMA.P_mo_449903.fEx_entropy_lower
  have h_dir := OMA.P_mo_449903.fEx_dirichlet_eq
  linarith
