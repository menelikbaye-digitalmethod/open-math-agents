import OMAStatements.S_mo_298936
import Mathlib

-- Problem: a local input-error bound need not control the global ODE error (MathOverflow 298936)
-- The kernel (t e^{-εt}, e^{-εt}) solves the linear system; on [0,1] both kernel entries lie in
-- [0,1], which gives the local bound. For the unit pulse on (0,1] and T = 3|K| + 5, ε = 1/T, the
-- first response component at T is at least (T - 1) e^{-1} > K.

open MeasureTheory

open OMA.S_mo_298936 in
theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  have hinput_int : Integrable input := by
    unfold input
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have hinput_val : ∀ s, input s = if s ∈ Set.Ioc (0 : ℝ) 1 then 1 else 0 := by
    intro s; unfold input; rw [Set.indicator_apply]
  have hinput01 : ∀ s, 0 ≤ input s ∧ input s ≤ 1 := by
    intro s; rw [hinput_val]; split_ifs <;> norm_num
  refine ⟨fun ε hε => ⟨?_, fun t => ?_, fun f hf t ht => ?_⟩, hinput_int, ?_, fun K => ?_⟩
  · simp [kernel]
  · have h2 : HasDerivAt (fun t => Real.exp (-ε * t)) (Real.exp (-ε * t) * (-ε * 1)) t :=
      ((hasDerivAt_id t).const_mul (-ε)).exp
    have h1 : HasDerivAt (fun t => t * Real.exp (-ε * t))
        (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε * 1))) t :=
      (hasDerivAt_id t).mul h2
    refine (h1.prodMk h2).congr_deriv ?_
    simp only [kernel, Prod.mk.injEq]
    constructor <;> ring
  · obtain ⟨ht0, ht1⟩ := ht
    have hfi : IntervalIntegrable f volume 0 t := hf.intervalIntegrable
    have key : ∀ g : ℝ → ℝ, Continuous g → (∀ s ∈ Set.Icc 0 t, |g s| ≤ 1) →
        |∫ s in (0 : ℝ)..t, f s * g s| ≤ ∫ s in (0 : ℝ)..t, |f s| := by
      intro g hg hgb
      have hi := hfi.mul_continuousOn hg.continuousOn
      calc |∫ s in (0 : ℝ)..t, f s * g s| = ‖∫ s in (0 : ℝ)..t, f s * g s‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (0 : ℝ)..t, ‖f s * g s‖ := intervalIntegral.norm_integral_le_integral_norm ht0
        _ ≤ ∫ s in (0 : ℝ)..t, |f s| := by
          refine intervalIntegral.integral_mono_on ht0 hi.norm hfi.abs fun s hs => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have := hgb s hs
          nlinarith [abs_nonneg (f s), abs_nonneg (g s)]
    have hexp : ∀ s ∈ Set.Icc 0 t, 0 < Real.exp (-ε * (t - s)) ∧ Real.exp (-ε * (t - s)) ≤ 1 := by
      intro s hs
      refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
      have := hs.2
      nlinarith
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]
      refine key (fun s => (t - s) * Real.exp (-ε * (t - s))) (by fun_prop) fun s hs => ?_
      obtain ⟨e0, e1⟩ := hexp s hs
      rw [abs_le]
      have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
      have hts1 : t - s ≤ 1 := by linarith [hs.1]
      constructor <;> nlinarith [mul_nonneg hts e0.le, mul_le_mul_of_nonneg_left e1 hts]
    · rw [Real.norm_eq_abs]
      refine key (fun s => Real.exp (-ε * (t - s))) (by fun_prop) fun s hs => ?_
      obtain ⟨e0, e1⟩ := hexp s hs
      rw [abs_of_pos e0]; exact e1
  · have e : (fun s => |input s|) = input := by
      funext s; exact abs_of_nonneg (hinput01 s).1
    rw [e]
    unfold input
    rw [integral_indicator measurableSet_Ioc]
    rw [Measure.restrict_restrict measurableSet_Ioc,
      show Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioc 0 1 by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, h.1⟩]
    simp
  · set T : ℝ := 3 * |K| + 5 with hT
    have hTpos : 0 < T := by positivity
    set ε : ℝ := 1 / T with hεdef
    have hε : 0 < ε := by positivity
    refine ⟨ε, T, hε, by have := abs_nonneg K; linarith, ?_⟩
    set c : ℝ := (T - 1) * Real.exp (-1) with hc
    have hfi : IntervalIntegrable input volume 0 T := hinput_int.intervalIntegrable
    have hcont : Continuous fun s => (T - s) * Real.exp (-ε * (T - s)) := by fun_prop
    have hi := hfi.mul_continuousOn hcont.continuousOn
    have hlow : ∫ s in (0 : ℝ)..T, input s * c ≤
        ∫ s in (0 : ℝ)..T, input s * ((T - s) * Real.exp (-ε * (T - s))) := by
      refine intervalIntegral.integral_mono_on hTpos.le (hfi.mul_const c) hi fun s hs => ?_
      rw [hinput_val]
      split_ifs with hs1
      · rw [one_mul, one_mul, hc]
        obtain ⟨hs0, hs1'⟩ := hs1
        have hTs : T - 1 ≤ T - s := by linarith
        have hex : Real.exp (-1) ≤ Real.exp (-ε * (T - s)) := by
          apply Real.exp_le_exp.2
          rw [hεdef]
          have : (1 / T) * (T - s) ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one hTpos]; linarith
          linarith
        have h1 : 0 ≤ T - 1 := by have := abs_nonneg K; linarith
        exact mul_le_mul hTs hex (Real.exp_pos _).le (by linarith)
      · simp
    have hint1 : ∫ s in (0 : ℝ)..T, input s = 1 := by
      rw [intervalIntegral.integral_of_le hTpos.le]
      unfold input
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        show Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc 0 T = Set.Ioc 0 1 by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
          constructor
          · exact fun h => h.1
          · intro h; refine ⟨h, h.1, ?_⟩; have := abs_nonneg K; linarith [h.2]]
      simp
    rw [intervalIntegral.integral_mul_const, hint1, one_mul] at hlow
    have hcK : K < c := by
      rw [hc]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he' : 1 / 3 < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (Real.exp_pos 1) he
      have hT1 : 0 < T - 1 := by rw [hT]; have := abs_nonneg K; linarith
      have hm := mul_lt_mul_of_pos_left he' hT1
      have := le_abs_self K
      linarith
    calc K < c := hcK
      _ ≤ ∫ s in (0 : ℝ)..T, input s * ((T - s) * Real.exp (-ε * (T - s))) := hlow
      _ ≤ |(response ε input T).1| := le_abs_self _
      _ ≤ ‖response ε input T‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
