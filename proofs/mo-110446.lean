import OMAStatements.S_mo_110446
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_110446.main := by
  intro K M ε T x₀ f g x y w hM hε hf hfM hg hx hy hint hxe hye t ht
  have hfc : Continuous f := hf.continuous
  have pt : ∀ s, ‖f (x s) - f (y s) * g (y s)‖ ≤ (K:ℝ) * ‖x s - y s‖ + M * ε := by
    intro s
    have h1 : ‖f (x s) - f (y s)‖ ≤ K * ‖x s - y s‖ := by
      have := hf.dist_le_mul (x s) (y s)
      simpa [Real.dist_eq] using this
    have h2 : ‖f (y s) * (1 - g (y s))‖ ≤ M * ε := by
      rw [norm_mul]; exact mul_le_mul (hfM _) (hg _) (norm_nonneg _) hM
    have : f (x s) - f (y s) * g (y s) = (f (x s) - f (y s)) + f (y s) * (1 - g (y s)) := by ring
    rw [this]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  set h : ℝ → ℝ := fun s => (K:ℝ) * ‖x s - y s‖ + M * ε with hh
  have hhc : Continuous h := by
    simp only [hh]; fun_prop
  set Ψ : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, h s with hΨ
  have key : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ Ψ t := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      exact Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ht.1, ht.2⟩))
    have i1 : IntervalIntegrable (fun s => f (x s)) volume 0 t :=
      (hfc.comp hx).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => f (y s) * g (y s)) volume 0 t :=
      hint.mono_set hsub
    have e1 := hxe t ht
    have e2 := hye t ht
    have : x t - y t = ∫ s in (0:ℝ)..t, (f (x s) - f (y s) * g (y s)) := by
      rw [intervalIntegral.integral_sub i1 i2, e1, e2]; ring
    rw [this]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 ?_ (hhc.intervalIntegrable _ _) ?_
    · exact (i1.sub i2).norm
    · intro s _; exact pt s
  have hder : ∀ s, HasDerivAt Ψ (h s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable _ _)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt
  have G := norm_le_gronwallBound_of_norm_deriv_right_le (f := Ψ) (f' := h) (a := 0) (b := T)
    (δ := 0) (K := (K:ℝ)) (ε := M * ε)
    (fun s _ => (hder s).continuousAt.continuousWithinAt)
    (fun s _ => (hder s).hasDerivWithinAt)
    (by simp [hΨ])
    (by
      intro s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have k := key s hs'
      have : 0 ≤ h s := by simp only [hh]; positivity
      rw [Real.norm_of_nonneg this]
      have h4 : ‖x s - y s‖ ≤ ‖Ψ s‖ := k.trans (Real.le_norm_self _)
      have h3 := mul_le_mul_of_nonneg_left h4 (NNReal.coe_nonneg K)
      show (K:ℝ) * ‖x s - y s‖ + M * ε ≤ (K:ℝ) * ‖Ψ s‖ + M * ε
      linarith)
  have G2 := G t ht
  have k := key t ht
  have hΨ0 : 0 ≤ Ψ t := by
    apply intervalIntegral.integral_nonneg ht.1
    intro s _; simp only [hh]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hΨ0] at G2
  refine k.trans (G2.trans ?_)
  rw [sub_zero]
  unfold gronwallBound
  have hKt : (K:ℝ) ≥ 0 := NNReal.coe_nonneg K
  have hp : 0 ≤ M * ε := by positivity
  split_ifs with h0
  · rw [h0]; simp <;> nlinarith [ht.1, mul_nonneg hM hε]
  · have hKp : 0 < (K:ℝ) := lt_of_le_of_ne hKt (Ne.symm h0)
    have := Real.add_one_le_exp (-((K:ℝ) * t))
    have hE : 0 < Real.exp ((K:ℝ) * t) := Real.exp_pos _
    have hm : Real.exp (-((K:ℝ)*t)) * Real.exp ((K:ℝ)*t) = 1 := by
      rw [← Real.exp_add]; simp
    have hb : Real.exp ((K:ℝ)*t) - 1 ≤ (K:ℝ) * t * Real.exp ((K:ℝ)*t) := by
      nlinarith [mul_le_mul_of_nonneg_right this hE.le]
    have : M * ε / K * (Real.exp ((K:ℝ) * (t)) - 1) ≤ M * ε / K * ((K:ℝ) * t * Real.exp ((K:ℝ)*t)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have e3 : M * ε / K * ((K:ℝ) * t * Real.exp ((K:ℝ)*t)) = ε * t * M * Real.exp ((K:ℝ)*t) := by
      field_simp
    simp only [zero_mul, zero_add]
    linarith
