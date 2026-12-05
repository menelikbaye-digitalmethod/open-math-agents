import OMAStatements.S_mo_182325
import Mathlib

namespace OMA.S_mo_182325

open Filter Topology MeasureTheory Polynomial

section Proof182325

open scoped BoundedContinuousFunction NNReal ENNReal

/-- Closed subset of bounded continuous functions supported in `[-1/2, 1/2]` with integral `1`. -/
private def X : Set (ℝ →ᵇ ℝ) :=
  {f | (∀ x : ℝ, 1 / 2 ≤ |x| → f x = 0) ∧ (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f s) = 1}

private lemma isClosed_X : IsClosed X := by
  have h1 : IsClosed {f : ℝ →ᵇ ℝ | ∀ x : ℝ, 1 / 2 ≤ |x| → f x = 0} := by
    have heq : {f : ℝ →ᵇ ℝ | ∀ x : ℝ, 1 / 2 ≤ |x| → f x = 0} =
        ⋂ x : ℝ, ⋂ _ : 1 / 2 ≤ |x|, {f : ℝ →ᵇ ℝ | f x = 0} := by
      ext f; simp
    rw [heq]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    have heval : Continuous (fun f : ℝ →ᵇ ℝ => f x) :=
      Metric.continuous_iff.mpr fun f ε hε =>
        ⟨ε, hε, fun g hfg => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist x) hfg⟩
    exact isClosed_eq heval continuous_const
  have h2 : IsClosed {f : ℝ →ᵇ ℝ | (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f s) = 1} := by
    have hcont : Continuous (fun f : ℝ →ᵇ ℝ => ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f s) := by
      rw [Metric.continuous_iff]
      intro f ε hε
      refine ⟨ε, hε, fun g hfg => ?_⟩
      rw [Real.dist_eq]
      have hint_f : IntervalIntegrable f volume (-1 / 2) (1 / 2) :=
        f.continuous.intervalIntegrable _ _
      have hint_g : IntervalIntegrable g volume (-1 / 2) (1 / 2) :=
        g.continuous.intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hint_g hint_f]
      have hbd : ∀ s ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2), ‖g s - f s‖ ≤ dist g f := fun s _ => by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact BoundedContinuousFunction.dist_coe_le_dist s
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
      rw [hlen, mul_one] at hle
      exact lt_of_le_of_lt hle hfg
    exact isClosed_eq hcont continuous_const
  exact h1.inter h2

private lemma isComplete_X : IsComplete X := isClosed_X.isComplete

private noncomputable def tent : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max 0 (2 - 4 * |x|))
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs)))
    2 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (by linarith [abs_nonneg x]))

private lemma tent_mem_X : tent ∈ X := by
  refine ⟨?_, ?_⟩
  · intro x hx
    change max 0 (2 - 4 * |x|) = 0
    exact max_eq_left (by linarith)
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (tent.continuous.intervalIntegrable (μ := volume) (-1 / 2) 0)
      (tent.continuous.intervalIntegrable (μ := volume) 0 (1 / 2))
    rw [← hsplit]
    have hL : (∫ s in (-1 / 2 : ℝ)..0, tent s) = ∫ s in (-1 / 2 : ℝ)..0, (2 + 4 * s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hs
      change max 0 (2 - 4 * |s|) = 2 + 4 * s
      rw [abs_of_nonpos hs.2]
      have h24 : 2 - 4 * -s = 2 + 4 * s := by ring
      rw [h24]
      exact max_eq_right (by linarith [hs.1])
    have hR : (∫ s in (0 : ℝ)..(1 / 2), tent s) = ∫ s in (0 : ℝ)..(1 / 2), (2 - 4 * s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      change max 0 (2 - 4 * |s|) = 2 - 4 * s
      rw [abs_of_nonneg hs.1]
      exact max_eq_right (by linarith [hs.2])
    rw [hL, hR]
    have h1 : (∫ s in (-1 / 2 : ℝ)..0, (2 + 4 * s)) = 1 / 2 := by
      have hd : ∀ s ∈ Set.uIcc (-1 / 2 : ℝ) 0, HasDerivAt (fun t : ℝ => 2 * t + 2 * t ^ 2) (2 + 4 * s) s := by
        intro s _
        have h := ((hasDerivAt_id s).const_mul 2).add ((hasDerivAt_pow 2 s).const_mul 2)
        have hval : 2 * (1 : ℝ) + 2 * ((2 : ℕ) * s ^ (2 - 1)) = 2 + 4 * s := by norm_num; ring
        rwa [hval] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) _ _)]
      norm_num
    have h2 : (∫ s in (0 : ℝ)..(1 / 2), (2 - 4 * s)) = 1 / 2 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ => 2 * t - 2 * t ^ 2) (2 - 4 * s) s := by
        intro s _
        have h := ((hasDerivAt_id s).const_mul 2).sub ((hasDerivAt_pow 2 s).const_mul 2)
        have hval : 2 * (1 : ℝ) - 2 * ((2 : ℕ) * s ^ (2 - 1)) = 2 - 4 * s := by norm_num; ring
        rwa [hval] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) _ _)]
      norm_num
    rw [h1, h2]; norm_num

private noncomputable def Tfun (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ∫ s in (3 * x - 1)..(3 * x + 1), f s

private lemma hasDerivAt_Tfun {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (Tfun f) ((9 / 2 : ℝ) * (f (3 * x + 1) - f (3 * x - 1))) x := by
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hF : ∀ t : ℝ, HasDerivAt F (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 t)
      (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  have hEq : Tfun f = fun y => (3 / 2 : ℝ) * (F (3 * y + 1) - F (3 * y - 1)) := by
    ext y
    unfold Tfun F
    congr 1
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (3 * y - 1))
      (hf.intervalIntegrable (μ := volume) (3 * y - 1) (3 * y + 1))
    linarith
  rw [hEq]
  have h1 : HasDerivAt (fun y : ℝ => 3 * y + 1) 3 x := by
    have := ((hasDerivAt_id x).const_mul 3).add_const (1 : ℝ)
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => 3 * y - 1) 3 x := by
    have := ((hasDerivAt_id x).const_mul 3).sub_const (1 : ℝ)
    simpa using this
  have hc1 := (hF (3 * x + 1)).comp x h1
  have hc2 := (hF (3 * x - 1)).comp x h2
  have hsub := (hc1.sub hc2).const_mul (3 / 2 : ℝ)
  have hval : (3 / 2 : ℝ) * (f (3 * x + 1) * 3 - f (3 * x - 1) * 3) =
      (9 / 2 : ℝ) * (f (3 * x + 1) - f (3 * x - 1)) := by ring
  rwa [hval] at hsub

private noncomputable def T (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (Tfun f)
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Tfun f.continuous x).continuousAt)
    (3 * ‖f‖)
    (fun x => by
      unfold Tfun
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have hbd : ∀ s ∈ Set.uIoc (3 * x - 1) (3 * x + 1), ‖f s‖ ≤ ‖f‖ := fun s _ =>
        BoundedContinuousFunction.norm_coe_le_norm f s
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |(3 * x + 1) - (3 * x - 1)| = 2 := by
        have : (3 * x + 1) - (3 * x - 1) = 2 := by ring
        rw [this]; norm_num
      rw [hlen] at hle
      linarith)

private lemma T_apply (f : ℝ →ᵇ ℝ) (x : ℝ) :
    T f x = (3 / 2 : ℝ) * ∫ s in (3 * x - 1)..(3 * x + 1), f s := rfl

private lemma T_mapsTo_X : Set.MapsTo T X X := by
  intro f hf
  obtain ⟨hsupp, hint⟩ := hf
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [T_apply]
    have hzero : ∫ s in (3 * x - 1)..(3 * x + 1), f s = 0 := by
      have h0 : ∀ s ∈ Set.uIcc (3 * x - 1) (3 * x + 1), f s = 0 := by
        intro s hs
        rw [Set.uIcc_of_le (by linarith : 3 * x - 1 ≤ 3 * x + 1)] at hs
        apply hsupp
        rcases le_or_gt 0 x with hxp | hxn
        · rw [abs_of_nonneg hxp] at hx
          have : 1 / 2 ≤ s := by linarith [hs.1]
          rw [abs_of_nonneg (by linarith)]; exact this
        · rw [abs_of_neg hxn] at hx
          have : s ≤ -1 / 2 := by linarith [hs.2]
          rw [abs_of_neg (by linarith)]; linarith
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]
  · let F : ℝ → ℝ := fun t => ∫ s in (-1 / 2 : ℝ)..t, f s
    have hF_cont : Continuous F :=
      intervalIntegral.continuous_primitive (fun a b => f.continuous.intervalIntegrable (μ := volume) a b) (-1 / 2)
    have hF_le : ∀ t : ℝ, t ≤ -1 / 2 → F t = 0 := fun t ht => by
      dsimp only [F]
      have h0 : ∀ s ∈ Set.uIcc (-1 / 2 : ℝ) t, f s = 0 := fun s hs => by
        rw [Set.uIcc_of_ge ht] at hs
        apply hsupp
        rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    have hF_ge : ∀ t : ℝ, 1 / 2 ≤ t → F t = 1 := fun t ht => by
      dsimp only [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (f.continuous.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
        (f.continuous.intervalIntegrable (μ := volume) (1 / 2) t)
      have h0 : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) t, f s = 0 := fun s hs => by
        rw [Set.uIcc_of_le ht] at hs
        apply hsupp
        rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
      rw [← hadd, hint, intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, add_zero]
    have hT_eq : ∀ x : ℝ, T f x = (3 / 2 : ℝ) * (F (3 * x + 1) - F (3 * x - 1)) := fun x => by
      rw [T_apply]; congr 1
      dsimp only [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (f.continuous.intervalIntegrable (μ := volume) (-1 / 2) (3 * x - 1))
        (f.continuous.intervalIntegrable (μ := volume) (3 * x - 1) (3 * x + 1))
      linarith
    simp_rw [hT_eq]
    have hc1 : Continuous (fun x : ℝ => F (3 * x + 1)) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => F (3 * x - 1)) := by fun_prop
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (hc1.intervalIntegrable (μ := volume) _ _)
        (hc2.intervalIntegrable (μ := volume) _ _)]
    have hI1 : (∫ x in (-1 / 2 : ℝ)..(1 / 2), F (3 * x + 1)) =
        (1 / 3 : ℝ) * ∫ u in (-1 / 2 : ℝ)..(5 / 2), F u := by
      rw [intervalIntegral.integral_comp_mul_add F (by norm_num : (3 : ℝ) ≠ 0) (1 : ℝ)]
      have ha : (3 : ℝ) * (-1 / 2) + 1 = -1 / 2 := by norm_num
      have hb : (3 : ℝ) * (1 / 2) + 1 = 5 / 2 := by norm_num
      rw [ha, hb, smul_eq_mul, one_div (3 : ℝ)]
    have hI2 : (∫ x in (-1 / 2 : ℝ)..(1 / 2), F (3 * x - 1)) =
        (1 / 3 : ℝ) * ∫ u in (-5 / 2 : ℝ)..(1 / 2), F u := by
      have hsub : (fun x : ℝ => F (3 * x - 1)) = (fun x : ℝ => F (3 * x + (-1))) := by
        ext x; ring_nf
      rw [hsub, intervalIntegral.integral_comp_mul_add F (by norm_num : (3 : ℝ) ≠ 0) (-1 : ℝ)]
      have ha : (3 : ℝ) * (-1 / 2) + (-1) = -5 / 2 := by norm_num
      have hb : (3 : ℝ) * (1 / 2) + (-1) = 1 / 2 := by norm_num
      rw [ha, hb, smul_eq_mul, one_div (3 : ℝ)]
    have hsplit1 : (∫ u in (-1 / 2 : ℝ)..(5 / 2), F u) =
        (∫ u in (-1 / 2 : ℝ)..(1 / 2), F u) + 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
        (hF_cont.intervalIntegrable (μ := volume) (1 / 2) (5 / 2))]
      congr 1
      have hcongr : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2), F u = 1 := fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] at hu
        exact hF_ge u hu.1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      norm_num
    have hsplit2 : (∫ u in (-5 / 2 : ℝ)..(1 / 2), F u) =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), F u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (μ := volume) (-5 / 2) (-1 / 2))
        (hF_cont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))]
      have hcongr : ∀ u ∈ Set.uIcc (-5 / 2 : ℝ) (-1 / 2), F u = 0 := fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (-5 / 2 : ℝ) ≤ -1 / 2)] at hu
        exact hF_le u hu.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, zero_add]
    rw [hI1, hI2, hsplit1, hsplit2]
    ring

private lemma T_contracting : ContractingWith (3 / 4 : ℝ≥0) (T_mapsTo_X.restrict T X X) := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro ⟨f, hf⟩ ⟨g, hg⟩
  change dist (T f) (T g) ≤ (3 / 4 : ℝ) * dist f g
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [Real.dist_eq, T_apply, T_apply, ← mul_sub,
    ← intervalIntegral.integral_sub
      (f.continuous.intervalIntegrable (μ := volume) _ _)
      (g.continuous.intervalIntegrable (μ := volume) _ _)]
  set h : ℝ → ℝ := fun s => f s - g s
  have hh_cont : Continuous h := f.continuous.sub g.continuous
  have hh_supp : ∀ s : ℝ, 1 / 2 ≤ |s| → h s = 0 := fun s hs => by
    simp only [h, hf.1 s hs, hg.1 s hs, sub_self]
  have hh_int : (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h s) = 0 := by
    rw [intervalIntegral.integral_sub
      (f.continuous.intervalIntegrable (μ := volume) _ _)
      (g.continuous.intervalIntegrable (μ := volume) _ _), hf.2, hg.2, sub_self]
  have hh_bd : ∀ s : ℝ, ‖h s‖ ≤ dist f g := fun s => by
    change |f s - g s| ≤ dist f g
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist s
  have hint_zero_left : ∀ a b : ℝ, a ≤ -1 / 2 → b ≤ -1 / 2 → (∫ s in a..b, h s) = 0 := fun a b ha hb => by
    have h0 : ∀ s ∈ Set.uIcc a b, h s = 0 := fun s hs => by
      apply hh_supp
      have hs2 : s ≤ -1 / 2 := le_trans hs.2 (max_le ha hb)
      rw [abs_of_neg (by linarith)]; linarith
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hint_zero_right : ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → (∫ s in a..b, h s) = 0 := fun a b ha hb => by
    have h0 : ∀ s ∈ Set.uIcc a b, h s = 0 := fun s hs => by
      apply hh_supp
      have hs1 : 1 / 2 ≤ s := le_trans (le_min ha hb) hs.1
      rw [abs_of_nonneg (by linarith)]; exact hs1
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hmain_int : |∫ s in (3 * x - 1)..(3 * x + 1), h s| ≤ (1 / 2 : ℝ) * dist f g := by
    have htail : ∀ t : ℝ, -1 / 2 ≤ t → t ≤ 1 / 2 →
        |∫ s in t..(1 / 2 : ℝ), h s| ≤ (1 / 2 : ℝ) * dist f g := fun t ht1 ht2 => by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 1 / 2)
          (f := h) (C := dist f g) (fun s _ => hh_bd s)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t)] at hle
        have h1 : 1 / 2 - t ≤ 1 / 2 := by linarith
        nlinarith [dist_nonneg (x := f) (y := g)]
      · have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (μ := volume) (-1 / 2) t)
          (hh_cont.intervalIntegrable (μ := volume) t (1 / 2))
        rw [hh_int] at hadd
        have heq : (∫ s in t..(1 / 2 : ℝ), h s) = -(∫ s in (-1 / 2 : ℝ)..t, h s) := by linarith
        rw [heq, abs_neg]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := t)
          (f := h) (C := dist f g) (fun s _ => hh_bd s)
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - (-1 / 2))] at hle
        have h1 : t - (-1 / 2) ≤ 1 / 2 := by linarith
        nlinarith [dist_nonneg (x := f) (y := g)]
    have hhead : ∀ t : ℝ, -1 / 2 ≤ t → t ≤ 1 / 2 →
        |∫ s in (-1 / 2 : ℝ)..t, h s| ≤ (1 / 2 : ℝ) * dist f g := fun t ht1 ht2 => by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable (μ := volume) (-1 / 2) t)
        (hh_cont.intervalIntegrable (μ := volume) t (1 / 2))
      rw [hh_int] at hadd
      have heq : (∫ s in (-1 / 2 : ℝ)..t, h s) = -(∫ s in t..(1 / 2 : ℝ), h s) := by linarith
      rw [heq, abs_neg]
      exact htail t ht1 ht2
    by_cases hx1 : 1 / 2 ≤ x
    · rw [hint_zero_right _ _ (by linarith) (by linarith), abs_zero]; positivity
    · by_cases hx2 : x ≤ -1 / 2
      · rw [hint_zero_left _ _ (by linarith) (by linarith), abs_zero]; positivity
      · by_cases hx3 : 1 / 6 ≤ x
        · have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hh_cont.intervalIntegrable (μ := volume) (3 * x - 1) (1 / 2))
            (hh_cont.intervalIntegrable (μ := volume) (1 / 2) (3 * x + 1))
          rw [← hadd, hint_zero_right (1 / 2) (3 * x + 1) le_rfl (by linarith), add_zero]
          exact htail (3 * x - 1) (by linarith) (by linarith)
        · by_cases hx4 : x ≤ -1 / 6
          · have hadd := intervalIntegral.integral_add_adjacent_intervals
              (hh_cont.intervalIntegrable (μ := volume) (3 * x - 1) (-1 / 2))
              (hh_cont.intervalIntegrable (μ := volume) (-1 / 2) (3 * x + 1))
            rw [← hadd, hint_zero_left (3 * x - 1) (-1 / 2) (by linarith) le_rfl, zero_add]
            exact hhead (3 * x + 1) (by linarith) (by linarith)
          · have hadd1 := intervalIntegral.integral_add_adjacent_intervals
              (hh_cont.intervalIntegrable (μ := volume) (3 * x - 1) (-1 / 2))
              (hh_cont.intervalIntegrable (μ := volume) (-1 / 2) (3 * x + 1))
            have hadd2 := intervalIntegral.integral_add_adjacent_intervals
              (hh_cont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
              (hh_cont.intervalIntegrable (μ := volume) (1 / 2) (3 * x + 1))
            rw [← hadd1, ← hadd2, hint_zero_left (3 * x - 1) (-1 / 2) (by linarith) le_rfl,
              hh_int, hint_zero_right (1 / 2) (3 * x + 1) le_rfl (by linarith),
              zero_add, zero_add, abs_zero]
            positivity
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  linarith

private lemma iteratedDeriv_comp_affine (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    ∀ x : ℝ, iteratedDeriv n (fun t => f (a * t + b)) x = a ^ n * iteratedDeriv n f (a * x + b) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => f (a * t + b)) =
        fun t => a ^ n * iteratedDeriv n f (a * t + b) := funext ih
    rw [hfun, deriv_const_mul_field']
    dsimp only
    have hcomp : deriv (fun t => iteratedDeriv n f (a * t + b)) x =
        a * deriv (iteratedDeriv n f) (a * x + b) := by
      have h2 := deriv_comp_mul_left a (f := fun y => iteratedDeriv n f (y + b)) x
      have h3 := deriv_comp_add_const (iteratedDeriv n f) b (a * x)
      rw [h2, h3, smul_eq_mul]
    rw [hcomp]
    ring

private def Kset : ℕ → Set ℝ
  | 0 => Set.Icc (-1 / 2 : ℝ) (1 / 2)
  | n + 1 => {x : ℝ | 3 * x + 1 ∈ Kset n ∨ 3 * x - 1 ∈ Kset n}

private lemma Kset_anti (n : ℕ) : Kset (n + 1) ⊆ Kset n := by
  induction n with
  | zero =>
    intro x hx
    simp only [Kset, Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  | succ n ih =>
    intro x hx
    simp only [Kset, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ih h)
    · exact Or.inr (ih h)

private lemma Kset_antitone : Antitone Kset :=
  antitone_nat_of_succ_le Kset_anti

private lemma isClosed_Kset (n : ℕ) : IsClosed (Kset n) := by
  induction n with
  | zero => exact isClosed_Icc
  | succ n ih =>
    have heq : Kset (n + 1) =
        ((fun x : ℝ => 3 * x + 1) ⁻¹' Kset n) ∪ ((fun x : ℝ => 3 * x - 1) ⁻¹' Kset n) := rfl
    rw [heq]
    exact (ih.preimage (by fun_prop)).union (ih.preimage (by fun_prop))

private lemma volume_preimage_three_mul_add (c : ℝ) (S : Set ℝ) :
    volume ((fun x : ℝ => 3 * x + c) ⁻¹' S) = (1 / 3 : ℝ≥0∞) * volume S := by
  have hcomp : (fun x : ℝ => 3 * x + c) ⁻¹' S = (fun x : ℝ => 3 * x) ⁻¹' ((fun y : ℝ => y + c) ⁻¹' S) := rfl
  rw [hcomp, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
    measure_preimage_add_right]
  have h3 : ENNReal.ofReal |(3 : ℝ)⁻¹| = (1 / 3 : ℝ≥0∞) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [h3]

private lemma volume_Kset_le (n : ℕ) : volume (Kset n) ≤ (2 / 3 : ℝ≥0∞) ^ n := by
  induction n with
  | zero =>
    simp only [Kset, Real.volume_Icc, pow_zero]
    have h1 : (1 / 2 : ℝ) - (-1 / 2) = 1 := by norm_num
    rw [h1, ENNReal.ofReal_one]
  | succ n ih =>
    have heq : Kset (n + 1) =
        ((fun x : ℝ => 3 * x + 1) ⁻¹' Kset n) ∪ ((fun x : ℝ => 3 * x + (-1)) ⁻¹' Kset n) := by
      ext x; simp [Kset, sub_eq_add_neg]
    rw [heq]
    calc volume (((fun x : ℝ => 3 * x + 1) ⁻¹' Kset n) ∪ ((fun x : ℝ => 3 * x + (-1)) ⁻¹' Kset n))
      _ ≤ volume ((fun x : ℝ => 3 * x + 1) ⁻¹' Kset n) +
            volume ((fun x : ℝ => 3 * x + (-1)) ⁻¹' Kset n) := measure_union_le _ _
      _ = (1 / 3 : ℝ≥0∞) * volume (Kset n) + (1 / 3 : ℝ≥0∞) * volume (Kset n) := by
        rw [volume_preimage_three_mul_add, volume_preimage_three_mul_add]
      _ = (2 / 3 : ℝ≥0∞) * volume (Kset n) := by
        rw [← add_mul]
        congr 1
        rw [← ENNReal.add_div, one_add_one_eq_two]
      _ ≤ (2 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) ^ n := mul_le_mul' le_rfl ih
      _ = (2 / 3 : ℝ≥0∞) ^ (n + 1) := by rw [pow_succ']

private lemma exists_supersmooth_nonpoly :
    ∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      LebesgueSupersmooth f ∧ BaireSupersmooth f ∧ ¬ IsPolynomialFun f := by
  obtain ⟨u, huX, hfix, -, -⟩ :=
    T_contracting.exists_fixedPoint' isComplete_X T_mapsTo_X tent_mem_X (edist_ne_top _ _)
  have hu_eq : ∀ x : ℝ, u x = Tfun u x := fun x => by
    have := congrArg (fun g : ℝ →ᵇ ℝ => g x) hfix.symm
    exact this
  have hderiv : ∀ x : ℝ, HasDerivAt (u : ℝ → ℝ) ((9 / 2 : ℝ) * (u (3 * x + 1) - u (3 * x - 1))) x := by
    intro x
    have h := hasDerivAt_Tfun u.continuous x
    have hfun : Tfun (u : ℝ → ℝ) = (u : ℝ → ℝ) := funext fun y => (hu_eq y).symm
    rwa [hfun] at h
  have hderiv_eq : deriv (u : ℝ → ℝ) = fun x => (9 / 2 : ℝ) * (u (3 * x + 1) - u (3 * x - 1)) :=
    funext fun x => (hderiv x).deriv
  have hdiff : Differentiable ℝ (u : ℝ → ℝ) := fun x => (hderiv x).differentiableAt
  have hsmooth_nat : ∀ n : ℕ, ContDiff ℝ n (u : ℝ → ℝ) := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr u.continuous
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
      rw [hderiv_eq]
      have h1 : ContDiff ℝ n (fun x : ℝ => u (3 * x + 1)) :=
        ih.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
      have h2 : ContDiff ℝ n (fun x : ℝ => u (3 * x - 1)) :=
        ih.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      exact contDiff_const.mul (h1.sub h2)
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u : ℝ → ℝ) :=
    contDiff_infty.mpr hsmooth_nat
  have hiter_rec : ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv (n + 1) (u : ℝ → ℝ) x =
        (9 / 2 : ℝ) * (3 : ℝ) ^ n *
          (iteratedDeriv n (u : ℝ → ℝ) (3 * x + 1) - iteratedDeriv n (u : ℝ → ℝ) (3 * x - 1)) := by
    intro n x
    rw [iteratedDeriv_succ', hderiv_eq]
    have h1 : ContDiff ℝ n (fun t : ℝ => u (3 * t + 1)) :=
      (hsmooth_nat n).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have h2 : ContDiff ℝ n (fun t : ℝ => u (3 * t - 1)) :=
      (hsmooth_nat n).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    rw [iteratedDeriv_const_mul_field (9 / 2)]
    have hsub_iter : iteratedDeriv n (fun t : ℝ => u (3 * t + 1) - u (3 * t - 1)) x =
        iteratedDeriv n (fun t : ℝ => u (3 * t + 1)) x -
          iteratedDeriv n (fun t : ℝ => u (3 * t - 1)) x :=
      iteratedDeriv_sub h1.contDiffAt h2.contDiffAt
    rw [hsub_iter]
    have ha := iteratedDeriv_comp_affine n (u : ℝ → ℝ) 3 1 x
    have hb := iteratedDeriv_comp_affine n (u : ℝ → ℝ) 3 (-1) x
    have hsub_fn : (fun t : ℝ => u (3 * t - 1)) = (fun t : ℝ => u (3 * t + (-1))) := by
      ext t; ring_nf
    rw [hsub_fn, ha, hb]
    have : 3 * x + -1 = 3 * x - 1 := by ring
    rw [this]; ring
  have hvanish : ∀ (n : ℕ) (x : ℝ), x ∉ Kset n → iteratedDeriv n (u : ℝ → ℝ) x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [iteratedDeriv_zero]
      apply huX.1
      simp only [Kset, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    | succ n ih =>
      intro x hx
      rw [hiter_rec]
      simp only [Kset, Set.mem_ofPred_eq, not_or] at hx
      rw [ih (3 * x + 1) hx.1, ih (3 * x - 1) hx.2, sub_self, mul_zero]
  set K : Set ℝ := ⋂ n : ℕ, Kset n
  have hK_vol : volume K = 0 := by
    have hle : ∀ n : ℕ, volume K ≤ (2 / 3 : ℝ≥0∞) ^ n := fun n =>
      le_trans (measure_mono (Set.iInter_subset Kset n)) (volume_Kset_le n)
    have htend : Tendsto (fun n : ℕ => (2 / 3 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [show (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    exact le_antisymm (ge_of_tendsto' htend hle) zero_le
  have hK_closed : IsClosed K := isClosed_iInter isClosed_Kset
  have hK_int : interior K = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hpos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr
    have hle : volume (Metric.ball x r) ≤ volume K :=
      measure_mono (hball.trans interior_subset)
    rw [hK_vol] at hle
    exact not_lt_of_ge hle hpos
  have hK_nwd : IsNowhereDense K := by
    rw [IsNowhereDense, hK_closed.closure_eq, hK_int]
  have hK_meagre : IsMeagre K := hK_nwd.isMeagre
  have hpointwise : ∀ (a : ℕ → ℝ) (x : ℝ), x ∈ Kᶜ →
      Tendsto (fun n => a n * iteratedDeriv n (u : ℝ → ℝ) x) atTop (𝓝 0) := by
    intro a x hx
    simp only [K, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
    obtain ⟨N, hN⟩ := hx
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hnot : x ∉ Kset n := fun hmem => hN (Kset_antitone hn hmem)
    dsimp only
    rw [hvanish n x hnot, mul_zero]
  refine ⟨(u : ℝ → ℝ), hsmooth, ?_, ?_, ?_⟩
  · intro a
    have hae : ∀ᵐ x : ℝ, x ∈ Kᶜ := by
      rw [ae_iff]
      simpa using hK_vol
    exact hae.mono fun x hx => hpointwise a x hx
  · intro a
    exact Filter.mem_of_superset hK_meagre fun x hx => hpointwise a x hx
  · rintro ⟨p, hp⟩
    have hp0 : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hsub : Set.range (fun n : ℕ => (n : ℝ) + 1) ⊆ {x : ℝ | p.IsRoot x} := by
        rintro _ ⟨n, rfl⟩
        show p.eval ((n : ℝ) + 1) = 0
        rw [← hp ((n : ℝ) + 1)]
        apply huX.1
        rw [abs_of_nonneg (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact Set.Infinite.mono hsub (Set.infinite_range_of_injective (fun m n h => by
        have : (m : ℝ) = n := by linarith
        exact Nat.cast_injective this))
    have hu0 : ∀ x : ℝ, u x = 0 := fun x => by rw [hp x, hp0, Polynomial.eval_zero]
    have hint0 : (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u s) = 0 := by
      simp_rw [hu0]; exact intervalIntegral.integral_zero
    linarith [huX.2]

theorem w_main :
    (∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ LebesgueSupersmooth f ∧
      ¬ IsPolynomialFun f) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ BaireSupersmooth f ∧
      ¬ IsPolynomialFun f) := by
  obtain ⟨f, hs, hl, hb, hnp⟩ := exists_supersmooth_nonpoly
  exact ⟨⟨f, hs, hl, hnp⟩, ⟨f, hs, hb, hnp⟩⟩

end Proof182325

end OMA.S_mo_182325

theorem OMA.solution : type_of% @OMA.S_mo_182325.main := OMA.S_mo_182325.w_main

