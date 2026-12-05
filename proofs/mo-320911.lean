import OMAStatements.S_mo_320911
import Mathlib

open OMA.S_mo_320911

private noncomputable def g (u : ℝ) : ℝ := u * Real.log u

private lemma g_neg (u : ℝ) : g (-u) = -g u := by
  unfold g
  rw [Real.log_neg_eq_log]
  ring

private lemma g_mul_pos {d : ℝ} (hd : 0 < d) (t : ℝ) :
    g (d * t) = (d * Real.log d) * t + d * g t := by
  by_cases ht : t = 0
  · simp [g, ht]
  · unfold g
    rw [Real.log_mul hd.ne' ht]
    ring

private lemma abs_g_le_six {t : ℝ} (ht : |t| ≤ 3) : |g t| ≤ 6 := by
  by_cases h0 : t = 0
  · simp [g, h0]
  · have hx : 0 < |t| := abs_pos.mpr h0
    have hgt : |g t| = |t| * |Real.log (|t|)| := by
      unfold g
      rw [abs_mul, Real.log_abs]
    rw [hgt]
    by_cases h1 : |t| ≤ 1
    · have hlog_nonpos : Real.log (|t|) ≤ 0 := Real.log_nonpos hx.le h1
      rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv]
      have hle : Real.log (|t|⁻¹) ≤ |t|⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      have hmul : |t| * Real.log (|t|⁻¹) ≤ |t| * (|t|⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hle hx.le
      have hsimp : |t| * (|t|⁻¹ - 1) = 1 - |t| := by
        field_simp [hx.ne']
      linarith
    · have h1' : 1 < |t| := lt_of_not_ge h1
      have hlog_nonneg : 0 ≤ Real.log (|t|) := Real.log_nonneg h1'.le
      rw [abs_of_nonneg hlog_nonneg]
      have hle : Real.log (|t|) ≤ |t| - 1 := Real.log_le_sub_one_of_pos hx
      have hle2 : Real.log (|t|) ≤ 2 := by linarith
      nlinarith

private lemma hasDerivAt_g {t : ℝ} (ht : 0 < t) : HasDerivAt g (Real.log t + 1) t := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hmul : HasDerivAt g (1 * Real.log t + t * t⁻¹) t := h1.mul h2
  have hsimp : 1 * Real.log t + t * t⁻¹ = Real.log t + 1 := by
    rw [one_mul, mul_inv_cancel₀ ht.ne']
  rw [hsimp] at hmul
  exact hmul

private lemma g_second_diff_unit {u : ℝ} (hu : 0 ≤ u) :
    |g (u + 1) + g (u - 1) - 2 * g u| ≤ 24 := by
  by_cases h2 : u ≤ 2
  · have hA : |g (u + 1)| ≤ 6 := abs_g_le_six (by rw [abs_le]; constructor <;> linarith)
    have hB : |g (u - 1)| ≤ 6 := abs_g_le_six (by rw [abs_le]; constructor <;> linarith)
    have hC : |g u| ≤ 6 := abs_g_le_six (by rw [abs_le]; constructor <;> linarith)
    have htri : |g (u + 1) + g (u - 1) - 2 * g u| ≤ |g (u + 1)| + |g (u - 1)| + 2 * |g u| := by
      rw [sub_eq_add_neg]
      have h1 := abs_add_le (g (u + 1) + g (u - 1)) (-(2 * g u))
      have h2' := abs_add_le (g (u + 1)) (g (u - 1))
      rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
      linarith
    linarith
  · have h2' : 2 < u := lt_of_not_ge h2
    have hmvt1 : ∃ ξ₁ ∈ Set.Ioo u (u + 1),
        Real.log ξ₁ + 1 = (g (u + 1) - g u) / ((u + 1) - u) := by
      apply exists_hasDerivAt_eq_slope g (fun t => Real.log t + 1) (by linarith)
      · exact Real.continuous_mul_log.continuousOn
      · intro t ht
        exact hasDerivAt_g (by linarith [ht.1])
    have hmvt2 : ∃ ξ₂ ∈ Set.Ioo (u - 1) u,
        Real.log ξ₂ + 1 = (g u - g (u - 1)) / (u - (u - 1)) := by
      apply exists_hasDerivAt_eq_slope g (fun t => Real.log t + 1) (by linarith)
      · exact Real.continuous_mul_log.continuousOn
      · intro t ht
        exact hasDerivAt_g (by linarith [ht.1])
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := hmvt1
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := hmvt2
    have hξ₁_pos : 0 < ξ₁ := by linarith [hξ₁.1]
    have hξ₂_pos : 0 < ξ₂ := by linarith [hξ₂.1]
    have hdiff : g (u + 1) + g (u - 1) - 2 * g u = Real.log (ξ₁ / ξ₂) := by
      have hs1 : Real.log ξ₁ + 1 = g (u + 1) - g u := by
        simpa using hslope₁
      have hs2 : Real.log ξ₂ + 1 = g u - g (u - 1) := by
        simpa using hslope₂
      rw [Real.log_div hξ₁_pos.ne' hξ₂_pos.ne']
      linarith
    rw [hdiff]
    have hratio_ge : 1 ≤ ξ₁ / ξ₂ := by
      rw [one_le_div hξ₂_pos]
      linarith [hξ₁.1, hξ₂.2]
    have hratio_le : ξ₁ / ξ₂ ≤ 3 := by
      rw [div_le_iff₀ hξ₂_pos]
      linarith [hξ₁.2, hξ₂.1]
    have hlog_nonneg : 0 ≤ Real.log (ξ₁ / ξ₂) := Real.log_nonneg hratio_ge
    have hlog_le : Real.log (ξ₁ / ξ₂) ≤ ξ₁ / ξ₂ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hξ₁_pos hξ₂_pos)
    rw [abs_of_nonneg hlog_nonneg]
    linarith

private lemma g_second_diff_pos (a : ℝ) {d : ℝ} (hd : 0 < d) :
    |g (a + d) + g (a - d) - 2 * g a| ≤ 24 * d := by
  suffices ∀ x : ℝ, 0 ≤ x → |g (x + d) + g (x - d) - 2 * g x| ≤ 24 * d by
    rcases le_total 0 a with ha | ha
    · exact this a ha
    · have h := this (-a) (by linarith)
      have heq : g (-a + d) + g (-a - d) - 2 * g (-a) = -(g (a + d) + g (a - d) - 2 * g a) := by
        have h1 : g (-a + d) = -g (a - d) := by
          rw [← g_neg]; congr 1; ring
        have h2 : g (-a - d) = -g (a + d) := by
          rw [← g_neg]; congr 1; ring
        rw [h1, h2, g_neg]
        ring
      rw [heq, abs_neg] at h
      exact h
  intro x hx
  set u := x / d
  have hu : 0 ≤ u := div_nonneg hx hd.le
  have hx' : x = d * u := by
    simp only [u]
    field_simp [hd.ne']
  have h1 : x + d = d * (u + 1) := by linarith
  have h2 : x - d = d * (u - 1) := by linarith
  have hscale : g (x + d) + g (x - d) - 2 * g x = d * (g (u + 1) + g (u - 1) - 2 * g u) := by
    rw [h1, h2, hx', g_mul_pos hd, g_mul_pos hd, g_mul_pos hd]
    ring
  rw [hscale, abs_mul, abs_of_pos hd]
  have hb := g_second_diff_unit hu
  nlinarith

private lemma g_second_diff (a d : ℝ) :
    |g (a + d) + g (a - d) - 2 * g a| ≤ 24 * |d| := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have h := g_second_diff_pos a (d := -d) (by linarith)
    rw [abs_of_neg hd]
    have heq : g (a + -d) + g (a - -d) - 2 * g a = g (a + d) + g (a - d) - 2 * g a := by
      congr 1; ring_nf
    linarith [heq ▸ h]
  · have hzero : g (a + 0) + g (a - 0) - 2 * g a = 0 := by
      simp only [add_zero, sub_zero]
      ring
    rw [hzero]
    simp
  · rw [abs_of_pos hd]
    exact g_second_diff_pos a hd

private lemma mem_ball_zero_prod {ε a b : ℝ} (ha : |a| < ε) (hb : |b| < ε) :
    (a, b) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt ha hb

private lemma flow_formula {ε r s : ℝ} {φ : ℝ × ℝ → ℝ}
    (hflow : IsLocalFlow (fun p : ℝ × ℝ => g p.1) ε φ)
    (hr_pos : 0 < r) (hr_le : r ≤ ε) (hs0 : 0 < s) (hsr : s < r) :
    ∀ t ∈ Set.Ioo (-r) r, φ (t, s) = Real.exp (Real.exp t * Real.log s) := by
  set I : Set ℝ := Set.Ioo (-r) r
  let ψ : ℝ → ℝ := fun t => φ (t, s)
  let target : ℝ → ℝ := fun t => Real.exp (Real.exp t * Real.log s)
  have hderiv : ∀ t ∈ I, HasDerivAt ψ (g (ψ t)) t := by
    intro t ht
    have hmem : (t, s) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      mem_ball_zero_prod (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
        (by rw [abs_of_pos hs0]; linarith)
    exact hflow.1 (t, s) hmem
  have hψ_contAt : ∀ t ∈ I, ContinuousAt ψ t := fun t ht => (hderiv t ht).continuousAt
  have htarget_cont : Continuous target :=
    Real.continuous_exp.comp (Real.continuous_exp.mul continuous_const)
  let U : Set ℝ := {t ∈ I | ψ t = target t}
  let V : Set ℝ := {t ∈ I | ψ t ≠ target t}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hI : I ∈ nhds t := isOpen_Ioo.mem_nhds ht.1
    have hne : {x : ℝ | ψ x ≠ target x} ∈ nhds t := by
      have hsub : ContinuousAt (fun x : ℝ => ψ x - target x) t :=
        (hψ_contAt t ht.1).sub htarget_cont.continuousAt
      filter_upwards [hsub.eventually_ne (sub_ne_zero.mpr ht.2)] with x hx
      exact sub_ne_zero.mp hx
    exact Filter.inter_mem hI hne
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have hψ_pos0 : 0 < ψ t₀ := by
      rw [ht₀.2]
      exact Real.exp_pos _
    have hI : I ∈ nhds t₀ := isOpen_Ioo.mem_nhds ht₀.1
    have hpos_nhds : {x : ℝ | 0 < ψ x} ∈ nhds t₀ :=
      (hψ_contAt t₀ ht₀.1).eventually (Ioi_mem_nhds hψ_pos0)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hI hpos_nhds)
    have hB_sub : Metric.ball t₀ δ ⊆ U := by
      let H : ℝ → ℝ := fun t => Real.exp (-t) * Real.log (ψ t)
      have hH_deriv : ∀ t ∈ Metric.ball t₀ δ, HasDerivAt H 0 t := by
        intro t ht
        have htI : t ∈ I := (hδ_sub ht).1
        have htpos : 0 < ψ t := (hδ_sub ht).2
        have he1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
          have h := (hasDerivAt_id t).neg.exp
          simpa using h
        have he2 : HasDerivAt (fun x : ℝ => Real.log (ψ x)) (g (ψ t) / ψ t) t :=
          (hderiv t htI).log htpos.ne'
        have hmul : HasDerivAt H
            ((-Real.exp (-t)) * Real.log (ψ t) + Real.exp (-t) * (g (ψ t) / ψ t)) t :=
          he1.mul he2
        have hzero : (-Real.exp (-t)) * Real.log (ψ t) + Real.exp (-t) * (g (ψ t) / ψ t) = 0 := by
          unfold g
          field_simp [htpos.ne']
          ring
        rw [hzero] at hmul
        exact hmul
      have hH_const : ∀ t ∈ Metric.ball t₀ δ, H t = H t₀ := by
        have hconst_le : ∀ a b : ℝ, a ∈ Metric.ball t₀ δ → b ∈ Metric.ball t₀ δ → a < b → H a = H b := by
          intro a b ha hb hab
          have hmem_Icc : ∀ x ∈ Set.Icc a b, x ∈ Metric.ball t₀ δ := by
            intro x hx
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
            constructor <;> linarith [hx.1, hx.2, ha.1, hb.2]
          obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hab
            (fun x hx => (hH_deriv x (hmem_Icc x hx)).continuousAt.continuousWithinAt)
            (fun x hx => hH_deriv x (hmem_Icc x ⟨hx.1.le, hx.2.le⟩))
          have hsub : H b - H a = 0 :=
            (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
          linarith
        intro t ht
        rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · exact hconst_le t t₀ ht (Metric.mem_ball_self hδ_pos) hlt
        · rfl
        · exact (hconst_le t₀ t (Metric.mem_ball_self hδ_pos) ht hgt).symm
      have hH0 : H t₀ = Real.log s := by
        simp only [H, ht₀.2, target, Real.log_exp]
        rw [← mul_assoc, ← Real.exp_add]
        simp
      intro t ht
      refine ⟨(hδ_sub ht).1, ?_⟩
      have hHt : Real.exp (-t) * Real.log (ψ t) = Real.log s := (hH_const t ht).trans hH0
      have hlog : Real.log (ψ t) = Real.exp t * Real.log s := by
        have hmul := congrArg (fun z => Real.exp t * z) hHt
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      calc ψ t = Real.exp (Real.log (ψ t)) := (Real.exp_log (hδ_sub ht).2).symm
        _ = target t := by rw [hlog]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) hB_sub
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hr_pos⟩
  have h0U : (0 : ℝ) ∈ U := by
    refine ⟨h0I, ?_⟩
    have h0mem : ((0 : ℝ), s) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      mem_ball_zero_prod (by simpa using (lt_of_lt_of_le hr_pos hr_le))
        (by rw [abs_of_pos hs0]; linarith)
    show φ (0, s) = Real.exp (Real.exp 0 * Real.log s)
    rw [hflow.2 s h0mem, Real.exp_zero, one_mul, Real.exp_log hs0]
  intro t ht
  by_contra hne
  have hIV : (I ∩ V).Nonempty := ⟨t, ht, ht, hne⟩
  have hIU : (I ∩ U).Nonempty := ⟨0, h0I, h0U⟩
  have hcover : I ⊆ U ∪ V := fun x hx => by
    by_cases h : ψ x = target x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_Ioo U V hU_open hV_open hcover hIU hIV
  exact hxV.2 hxU.2

theorem OMA.solution : type_of% @OMA.S_mo_320911.main := by
  refine ⟨fun p : ℝ × ℝ => g p.1, ?_, ?_⟩
  · refine ⟨(Real.continuous_mul_log.comp continuous_fst).continuousOn, 24, ?_⟩
    intro x h _ _ _
    have h1 := g_second_diff x.1 h.1
    have hnorm : |h.1| ≤ ‖h‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_fst_le h
    change |g (x.1 + h.1) + g (x.1 - h.1) - 2 * g x.1| ≤ 24 * ‖h‖
    linarith
  · intro ε hε φ hflow hZ
    set r : ℝ := min ε (1 / 2)
    have hr_pos : 0 < r := lt_min hε (by norm_num)
    have hr_le : r ≤ ε := min_le_left _ _
    set t₀ : ℝ := -r / 2 with ht₀_def
    have ht₀_mem : t₀ ∈ Set.Ioo (-r) r := ⟨by linarith [ht₀_def], by linarith [ht₀_def]⟩
    have ht₀_neg : t₀ < 0 := by linarith [ht₀_def]
    have ht₀_abs : |t₀| < ε := by
      rw [abs_lt]
      constructor <;> linarith [ht₀_mem.1, ht₀_mem.2]
    set α : ℝ := Real.exp t₀
    have hα_pos : 0 < α := Real.exp_pos t₀
    have hα_lt : α < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr ht₀_neg
    have hφ_rpow : ∀ s : ℝ, 0 < s → s < r → φ (t₀, s) = s ^ α := by
      intro s hs0 hsr
      rw [flow_formula hflow hr_pos hr_le hs0 hsr t₀ ht₀_mem, Real.rpow_def_of_pos hs0, mul_comm]
    have hφ0 : φ (t₀, 0) = 0 := by
      let s : ℕ → ℝ := fun n => r / (n + 2 : ℝ)
      have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        simpa [s] using tendsto_const_nhds.div_atTop h1
      have hpair_tendsto : Filter.Tendsto (fun n : ℕ => (t₀, s n)) Filter.atTop (nhds (t₀, 0)) :=
        tendsto_const_nhds.prodMk_nhds hs_tendsto
      have h0mem : (t₀, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
        mem_ball_zero_prod ht₀_abs (by simpa using hε)
      have hcontAt : ContinuousAt φ (t₀, (0 : ℝ)) :=
        hZ.1.continuousAt (Metric.isOpen_ball.mem_nhds h0mem)
      have hlim1 : Filter.Tendsto (fun n : ℕ => φ (t₀, s n)) Filter.atTop (nhds (φ (t₀, 0))) :=
        hcontAt.tendsto.comp hpair_tendsto
      have hlim2 : Filter.Tendsto (fun n : ℕ => (s n) ^ α) Filter.atTop (nhds 0) := by
        have h := (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp hs_tendsto
        simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using h
      have heq : (fun n : ℕ => φ (t₀, s n)) = (fun n : ℕ => (s n) ^ α) := by
        ext n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hs_pos : 0 < s n := div_pos hr_pos hn_pos
        have hs_lt : s n < r := by
          dsimp only [s]
          rw [div_lt_iff₀ hn_pos]
          have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith
        exact hφ_rpow (s n) hs_pos hs_lt
      rw [heq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    obtain ⟨C, hC⟩ := hZ.2
    have hc_pos : 0 < 2 - (2 : ℝ) ^ α := by
      have h : (2 : ℝ) ^ α < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα_lt
      simpa using sub_pos.mpr h
    have hbound : ∀ h : ℝ, 0 < h → h < r / 2 → 2 - (2 : ℝ) ^ α ≤ C * h ^ (1 - α) := by
      intro h hh0 hhr
      have hx_mem : (t₀, h) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
        mem_ball_zero_prod ht₀_abs (by rw [abs_of_pos hh0]; linarith)
      have hxp_mem : (t₀, h) + (0, h) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
        show (t₀ + 0, h + h) ∈ Metric.ball (0 : ℝ × ℝ) ε
        rw [add_zero]
        exact mem_ball_zero_prod ht₀_abs (by rw [abs_of_pos (by linarith)]; linarith)
      have hxm_mem : (t₀, h) - (0, h) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
        show (t₀ - 0, h - h) ∈ Metric.ball (0 : ℝ × ℝ) ε
        rw [sub_zero, sub_self]
        exact mem_ball_zero_prod ht₀_abs (by simpa using hε)
      have hZapp := hC (t₀, h) (0, h) hx_mem hxp_mem hxm_mem
      have hnorm : ‖((0 : ℝ), h)‖ = h := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_of_pos hh0]
        exact max_eq_right hh0.le
      have hp : φ ((t₀, h) + (0, h)) = (2 : ℝ) ^ α * h ^ α := by
        have h1 : (t₀, h) + (0, h) = (t₀, 2 * h) := Prod.ext (by simp) (by dsimp; ring)
        rw [h1, hφ_rpow (2 * h) (by linarith) (by linarith), Real.mul_rpow (by norm_num) hh0.le]
      have hm : φ ((t₀, h) - (0, h)) = 0 := by
        have h1 : (t₀, h) - (0, h) = (t₀, 0) := Prod.ext (by simp) (by simp)
        rw [h1, hφ0]
      have hmid : φ (t₀, h) = h ^ α := hφ_rpow h hh0 (by linarith)
      rw [hp, hm, hmid, hnorm] at hZapp
      have hpow_pos : 0 < h ^ α := Real.rpow_pos_of_pos hh0 α
      have habs : |(2 : ℝ) ^ α * h ^ α + 0 - 2 * h ^ α| = (2 - (2 : ℝ) ^ α) * h ^ α := by
        have heq : (2 : ℝ) ^ α * h ^ α + 0 - 2 * h ^ α = -((2 - (2 : ℝ) ^ α) * h ^ α) := by ring
        rw [heq, abs_neg, abs_of_pos (mul_pos hc_pos hpow_pos)]
      rw [habs] at hZapp
      have hsplit : h = h ^ (1 - α) * h ^ α := by
        rw [← Real.rpow_add hh0]
        ring_nf
        simp
      have hZapp' : (2 - (2 : ℝ) ^ α) * h ^ α ≤ C * h ^ (1 - α) * h ^ α := by
        calc (2 - (2 : ℝ) ^ α) * h ^ α ≤ C * h := hZapp
          _ = C * (h ^ (1 - α) * h ^ α) := by rw [← hsplit]
          _ = C * h ^ (1 - α) * h ^ α := by ring
      exact le_of_mul_le_mul_right hZapp' hpow_pos
    let hn : ℕ → ℝ := fun n => r / (4 * ((n : ℝ) + 1))
    have hn_tendsto : Filter.Tendsto hn Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [hn] using tendsto_const_nhds.div_atTop h1
    have hβ_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    have hlim : Filter.Tendsto (fun n : ℕ => C * (hn n) ^ (1 - α)) Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_rpow_const hβ_pos.le).continuousAt.tendsto.comp hn_tendsto
      have h2 := h1.const_mul C
      simpa [Function.comp_def, Real.zero_rpow hβ_pos.ne'] using h2
    have hle0 : 2 - (2 : ℝ) ^ α ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards with n
      have hd_pos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
      have hh0 : 0 < hn n := div_pos hr_pos hd_pos
      have hhr : hn n < r / 2 := by
        dsimp only [hn]
        rw [div_lt_div_iff₀ hd_pos (by norm_num)]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      exact hbound (hn n) hh0 hhr
    linarith
