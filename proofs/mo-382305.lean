import OMAStatements.S_mo_382305
import Mathlib

namespace OMA.P_mo_382305

open Set Filter Topology

/-- clamp to the interval [-δ, δ] -/
noncomputable def cl (δ s : ℝ) : ℝ := max (-δ) (min δ s)

lemma cl_cont (δ : ℝ) : Continuous (cl δ) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma cl_mem {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) : cl δ s ∈ Icc (-δ) δ := by
  unfold cl
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma cl_eq {δ s : ℝ} (hs : s ∈ Icc (-δ) δ) : cl δ s = s := by
  unfold cl
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- h composed with the clamp -/
noncomputable def kk (h : ℝ → ℝ) (δ s : ℝ) : ℝ := h (cl δ s)

/-- the denominator 1 - s - s^2 h(s), clamped -/
noncomputable def DD (h : ℝ → ℝ) (δ s : ℝ) : ℝ := 1 - cl δ s - (cl δ s) ^ 2 * kk h δ s

/-- the regular part of 1/(s^2 - s^3 - s^4 h(s)) -/
noncomputable def rr (h : ℝ → ℝ) (δ s : ℝ) : ℝ :=
  (1 + kk h δ s + cl δ s * kk h δ s) / DD h δ s

/-- the time needed to go from α down to x -/
noncomputable def GG (h : ℝ → ℝ) (δ α x : ℝ) : ℝ :=
  1 / x - 1 / α + Real.log α - Real.log x + ∫ s in x..α, rr h δ s

/-- derivative of GG -/
noncomputable def GP (h : ℝ → ℝ) (δ x : ℝ) : ℝ := -(1 / x ^ 2) - 1 / x - rr h δ x

open Classical in
/-- the inverse of GG on (0, δ) -/
noncomputable def gg (h : ℝ → ℝ) (δ α t : ℝ) : ℝ :=
  if hh : ∃ x, x ∈ Ioo 0 δ ∧ GG h δ α x = t then Classical.choose hh else 0

lemma core (h : ℝ → ℝ) (δ M : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hM : 1 ≤ M)
    (hδM : δ * M ≤ 1 / 4) (hc : ContinuousOn h (Icc (-δ) δ))
    (hb : ∀ x ∈ Icc (-δ) δ, |h x| ≤ M) (α : ℝ) (hα : 0 < α) (hαδ : α < δ) :
    ∃ g y : ℝ → ℝ,
      (g 0 = α ∧ ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt g
            (-((g t) ^ 2) + (g t) ^ 3 + (g t) ^ 4 * h (g t))
            (Set.Ici 0) t) ∧
        (∀ u : ℝ → ℝ, (u 0 = α ∧ ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt u
            (-((u t) ^ 2) + (u t) ^ 3 + (u t) ^ 4 * h (u t))
            (Set.Ici 0) t) → Set.EqOn u g (Set.Ici 0)) ∧
        y 0 = 0 ∧
        (∃ C : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), |y t| ≤ C) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), g t ≠ 0 ∧
          α / g t = 1 + α * t - α * Real.log (1 + α * t) - α * y t := by
  have cc := cl_cont δ
  have kc : Continuous (kk h δ) := hc.comp_continuous cc (cl_mem hδ.le)
  have kb : ∀ s, |kk h δ s| ≤ M := fun s => hb _ (cl_mem hδ.le s)
  have Dpos : ∀ s, 1 / 2 ≤ DD h δ s := by
    intro s
    have h1 := cl_mem hδ.le s
    have h2 := abs_le.1 (kb s)
    have h3 : (cl δ s) ^ 2 ≤ δ ^ 2 := by nlinarith [h1.1, h1.2]
    have h4 : (cl δ s) ^ 2 * kk h δ s ≤ δ ^ 2 * M :=
      calc (cl δ s) ^ 2 * kk h δ s ≤ (cl δ s) ^ 2 * M :=
            mul_le_mul_of_nonneg_left h2.2 (sq_nonneg _)
        _ ≤ δ ^ 2 * M := mul_le_mul_of_nonneg_right h3 (by linarith)
    have h5 : δ ^ 2 * M ≤ 1 / 16 := by nlinarith
    unfold DD
    linarith [h1.2]
  have Dc : Continuous (DD h δ) := (continuous_const.sub cc).sub ((cc.pow 2).mul kc)
  have rc : Continuous (rr h δ) :=
    ((continuous_const.add kc).add (cc.mul kc)).div Dc (fun s => by linarith [Dpos s])
  set K : ℝ := 2 * (1 + 2 * M) with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have rb : ∀ s, |rr h δ s| ≤ K := by
    intro s
    have hD := Dpos s
    have h1 := cl_mem hδ.le s
    have hck : |cl δ s * kk h δ s| ≤ M := by
      rw [abs_mul]
      calc |cl δ s| * |kk h δ s| ≤ 1 * M :=
            mul_le_mul (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (kb s)
              (abs_nonneg _) (by norm_num)
        _ = M := one_mul M
    have hnum : |1 + kk h δ s + cl δ s * kk h δ s| ≤ 1 + 2 * M := by
      have a1 := abs_le.1 hck
      have a2 := abs_le.1 (kb s)
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    unfold rr
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < DD h δ s), div_le_iff₀ (by linarith)]
    have : K * (1 / 2) ≤ K * DD h δ s := mul_le_mul_of_nonneg_left hD hK0
    rw [hK] at this ⊢
    linarith
  have Ib : ∀ x ∈ Ioo 0 δ, |∫ s in x..α, rr h δ s| ≤ K := by
    intro x hx
    have h1 : ‖∫ s in x..α, rr h δ s‖ ≤ K * |α - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => rb s)
    have h2 : |α - x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [Real.norm_eq_abs] at h1
    calc |∫ s in x..α, rr h δ s| ≤ K * |α - x| := h1
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left h2 hK0
      _ = K := mul_one K
  have Gderiv : ∀ x ∈ Ioo 0 δ, HasDerivAt (GG h δ α) (GP h δ x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
      have := hasDerivAt_inv hx.1.ne'
      simpa [one_div] using this
    have h2 : HasDerivAt Real.log (1 / x) x := by
      simpa using Real.hasDerivAt_log hx.1.ne'
    have h3 : HasDerivAt (fun u => ∫ s in u..α, rr h δ s) (-rr h δ x) x :=
      intervalIntegral.integral_hasDerivAt_left (rc.intervalIntegrable _ _)
        (rc.stronglyMeasurableAtFilter _ _) rc.continuousAt
    have h4 : HasDerivAt (fun x : ℝ => 1 / x - 1 / α + Real.log α - Real.log x
        + ∫ s in x..α, rr h δ s) (-(1 / x ^ 2) - 1 / x + -rr h δ x) x :=
      (((h1.sub_const (1 / α)).add_const (Real.log α)).sub h2).add h3
    have h5 : GP h δ x = -(1 / x ^ 2) - 1 / x + -rr h δ x := by unfold GP; ring
    rw [h5]
    exact h4
  have Dx : ∀ x ∈ Ioo 0 δ, DD h δ x = 1 - x - x ^ 2 * h x := by
    intro x hx
    have : cl δ x = x := cl_eq ⟨by linarith [hx.1], hx.2.le⟩
    unfold DD kk
    rw [this]
  have Gf : ∀ x ∈ Ioo 0 δ, GP h δ x * (-(x ^ 2) + x ^ 3 + x ^ 4 * h x) = 1 := by
    intro x hx
    have hcl : cl δ x = x := cl_eq ⟨by linarith [hx.1], hx.2.le⟩
    have hd := Dx x hx
    have hd2 : (1 : ℝ) - x - x ^ 2 * h x ≠ 0 := by
      have := Dpos x
      rw [hd] at this
      linarith
    have hx0 : x ≠ 0 := hx.1.ne'
    unfold GP rr
    rw [hd]
    unfold kk
    rw [hcl]
    field_simp
    ring
  have fneg : ∀ x ∈ Ioo 0 δ, -(x ^ 2) + x ^ 3 + x ^ 4 * h x < 0 := by
    intro x hx
    have := Dpos x
    rw [Dx x hx] at this
    have hx2 : 0 < x ^ 2 := pow_pos hx.1 2
    have : -(x ^ 2) + x ^ 3 + x ^ 4 * h x = -(x ^ 2 * (1 - x - x ^ 2 * h x)) := by ring
    rw [this]
    have : 0 < x ^ 2 * (1 - x - x ^ 2 * h x) := mul_pos hx2 (by linarith)
    linarith
  have GPneg : ∀ x ∈ Ioo 0 δ, GP h δ x < 0 := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have h1 := Gf x hx
    have h2 := fneg x hx
    nlinarith
  have Ganti : StrictAntiOn (GG h δ α) (Ioo 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 δ)
    · exact fun x hx => (Gderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(Gderiv x hx).deriv]
      exact GPneg x hx
  have Gα : GG h δ α α = 0 := by simp [GG]
  have hαm : α ∈ Ioo 0 δ := ⟨hα, hαδ⟩
  have hex : ∀ t, 0 ≤ t → ∃ x ∈ Ioc 0 α, GG h δ α x = t := by
    intro t ht
    have hia : 0 < 1 / α := by positivity
    set P : ℝ := t + 1 / α + K + 1 with hP
    have hPpos : 0 < P := by rw [hP]; linarith
    have hx0 : 0 < 1 / P := by positivity
    have hx0α : 1 / P ≤ α := by
      have : 1 / P ≤ 1 / (1 / α) := one_div_le_one_div_of_le hia (by rw [hP]; linarith)
      simpa using this
    have hx0m : 1 / P ∈ Ioo 0 δ := ⟨hx0, by linarith⟩
    have hG : t ≤ GG h δ α (1 / P) := by
      have h1 := abs_le.1 (Ib _ hx0m)
      have h2 : Real.log (1 / P) ≤ Real.log α := Real.log_le_log hx0 hx0α
      have h3 : 1 / (1 / P) = P := by simp
      unfold GG
      rw [h3]
      rw [hP] at h1 ⊢
      linarith [h1.1]
    have hcont : ContinuousOn (GG h δ α) (Icc (1 / P) α) := fun y hy =>
      (Gderiv y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
    have := intermediate_value_Icc' hx0α hcont
    obtain ⟨x, hx, hxt⟩ := this ⟨by rw [Gα]; exact ht, hG⟩
    exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, hxt⟩
  have gspec : ∀ t, (∃ x, x ∈ Ioo 0 δ ∧ GG h δ α x = t) →
      gg h δ α t ∈ Ioo 0 δ ∧ GG h δ α (gg h δ α t) = t := by
    intro t ht
    unfold gg
    rw [dif_pos ht]
    exact Classical.choose_spec ht
  have guniq : ∀ t x, x ∈ Ioo 0 δ → GG h δ α x = t → gg h δ α t = x := by
    intro t x hx hxt
    have := gspec t ⟨x, hx, hxt⟩
    exact Ganti.injOn this.1 hx (this.2.trans hxt.symm)
  have gmem : ∀ t, 0 ≤ t → gg h δ α t ∈ Ioc 0 α ∧ GG h δ α (gg h δ α t) = t := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := hex t ht
    have := guniq t x ⟨hx.1, by linarith [hx.2]⟩ hxt
    rw [this]
    exact ⟨hx, hxt⟩
  have gmemo : ∀ t, 0 ≤ t → gg h δ α t ∈ Ioo 0 δ := fun t ht =>
    ⟨(gmem t ht).1.1, by linarith [(gmem t ht).1.2]⟩
  have g0 : gg h δ α 0 = α := guniq 0 α hαm Gα
  have gderiv : ∀ t, 0 ≤ t → HasDerivAt (gg h δ α) (GP h δ (gg h δ α t))⁻¹ t := by
    intro t ht
    obtain ⟨hxm, hxt⟩ := gmem t ht
    have hxδ := gmemo t ht
    set x := gg h δ α t with hxdef
    have hne : GP h δ x ≠ 0 := (GPneg x hxδ).ne
    have hGPc : ContinuousAt (GP h δ) x := by
      have hx0 : x ≠ 0 := hxδ.1.ne'
      unfold GP
      exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx0)).neg.sub
        (continuousAt_const.div continuousAt_id hx0)).sub rc.continuousAt
    have hs : HasStrictDerivAt (GG h δ α) (GP h δ x) x := by
      apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt _ hGPc
      filter_upwards [isOpen_Ioo.mem_nhds hxδ] with y hy using Gderiv y hy
    have h1 := hs.to_localInverse hne
    have h2 := hs.eventually_right_inverse hne
    have h3 : hs.localInverse (GG h δ α) (GP h δ x) x hne (GG h δ α x) = x :=
      (hs.eventually_left_inverse hne).self_of_nhds
    have h4 : ∀ᶠ y in 𝓝 (GG h δ α x),
        hs.localInverse (GG h δ α) (GP h δ x) x hne y ∈ Ioo 0 δ := by
      apply h1.hasDerivAt.continuousAt.preimage_mem_nhds
      rw [h3]
      exact isOpen_Ioo.mem_nhds hxδ
    have h5 : gg h δ α =ᶠ[𝓝 (GG h δ α x)] hs.localInverse (GG h δ α) (GP h δ x) x hne := by
      filter_upwards [h2, h4] with y hy1 hy2 using guniq y _ hy2 hy1
    have h6 := h1.hasDerivAt.congr_of_eventuallyEq h5
    rw [hxt] at h6
    exact h6
  have finv : ∀ x ∈ Ioo 0 δ, (GP h δ x)⁻¹ = -(x ^ 2) + x ^ 3 + x ^ 4 * h x := by
    intro x hx
    exact (eq_inv_of_mul_eq_one_right (Gf x hx)).symm
  have gD : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (gg h δ α)
      (-((gg h δ α t) ^ 2) + (gg h δ α t) ^ 3 + (gg h δ α t) ^ 4 * h (gg h δ α t))
      (Set.Ici 0) t := by
    intro t ht
    have := (gderiv t ht).hasDerivWithinAt (s := Ici 0)
    rw [finv _ (gmemo t ht)] at this
    exact this
  -- the function y
  set y : ℝ → ℝ := fun t => (1 + α * t - α * Real.log (1 + α * t) - α / gg h δ α t) / α with hy
  have hαy : ∀ t, α * y t = 1 + α * t - α * Real.log (1 + α * t) - α / gg h δ α t := by
    intro t
    rw [hy]
    exact mul_div_cancel₀ _ hα.ne'
  refine ⟨gg h δ α, y, ⟨g0, gD⟩, ?_, ?_, ?_, ?_⟩
  · -- uniqueness
    rintro u ⟨hu0, hud⟩ t ht
    have key : Icc 0 t ⊆ {s | u s = gg h δ α s} := by
      apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      · have hc1 : ContinuousOn (fun s => u s - gg h δ α s) (Icc 0 t) := fun s hs =>
          ((hud s hs.1).continuousWithinAt.mono Icc_subset_Ici_self).sub
            ((gderiv s hs.1).continuousAt.continuousWithinAt)
        have := hc1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
        convert this using 1
        ext s
        simp [sub_eq_zero, and_comm]
      · show u 0 = gg h δ α 0
        rw [hu0, g0]
      · rintro x ⟨hx1, hx2⟩
        have hx1' : u x = gg h δ α x := hx1
        have hux : u x ∈ Ioo 0 δ := by rw [hx1']; exact gmemo x hx2.1
        have hcw : ContinuousWithinAt u (Ici 0) x := (hud x hx2.1).continuousWithinAt
        have hev : u ⁻¹' Ioo 0 δ ∈ 𝓝[Ici 0] x := hcw (isOpen_Ioo.mem_nhds hux)
        obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
        refine Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : x < x + η)) ?_
        intro s hs
        have hin : ∀ w ∈ Icc x s, u w ∈ Ioo 0 δ := by
          intro w hw
          apply hsub
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hw.1, hw.2, hs.1, hs.2]
          · exact hx2.1.trans hw.1
        have hF : ∀ w ∈ Icc x s, HasDerivWithinAt (fun w => GG h δ α (u w) - w) 0 (Ici x) w := by
          intro w hw
          have h1 := (Gderiv (u w) (hin w hw)).comp_hasDerivWithinAt w
            ((hud w (hx2.1.trans hw.1)).mono (Ici_subset_Ici.2 hx2.1))
          have h2 := h1.sub (hasDerivWithinAt_id w (Ici x))
          rw [Gf (u w) (hin w hw), sub_self] at h2
          exact h2
        have hconst := constant_of_has_deriv_right_zero
          (fun w hw => (hF w hw).continuousWithinAt.mono Icc_subset_Ici_self)
          (fun w hw => (hF w ⟨hw.1, hw.2.le⟩).mono (Ici_subset_Ici.2 hw.1))
          s ⟨hs.1.le, le_rfl⟩
        have hgx := (gmem x hx2.1).2
        have hconst : GG h δ α (u s) - s = GG h δ α (u x) - x := hconst
        rw [hx1', hgx, sub_self] at hconst
        have hGs : GG h δ α (u s) = s := by linarith
        show u s = gg h δ α s
        exact (guniq s (u s) (hin s ⟨hs.1.le, le_rfl⟩) hGs).symm
    exact key ⟨ht, le_rfl⟩
  · -- y 0 = 0
    rw [hy]
    simp [g0, hα.ne']
  · -- boundedness
    refine ⟨Real.log (1 + α + α * K) + Real.log (1 + α * K) + K, ?_⟩
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    obtain ⟨hxm, hxt⟩ := gmem t ht0
    have hxδ := gmemo t ht0
    set x := gg h δ α t with hxdef
    have hI := abs_le.1 (Ib x hxδ)
    set I := ∫ s in x..α, rr h δ s with hIdef
    have hu1 : 1 ≤ α / x := (one_le_div hxm.1).2 hxm.2
    set u := α / x with hu
    have hL : Real.log u = Real.log α - Real.log x := Real.log_div hα.ne' hxm.1.ne'
    have hL0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hLu : Real.log u ≤ u := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
      linarith
    have e2 : 1 + α * t = u + α * Real.log u + α * I := by
      rw [← hxt, hL, hu]
      unfold GG
      have hx0 : x ≠ 0 := hxm.1.ne'
      have hα0 : α ≠ 0 := hα.ne'
      field_simp
      ring
    have e1 := hαy t
    have e3 : α * (y t - (Real.log u + I - Real.log (1 + α * t))) = 0 := by
      linear_combination e1 + e2
    have e4 : y t = Real.log u + I - Real.log (1 + α * t) := by
      have := (mul_eq_zero.1 e3).resolve_left hα.ne'
      linarith
    have hv1 : 1 ≤ 1 + α * t := by nlinarith
    have hαK : 0 ≤ α * K := mul_nonneg hα.le hK0
    have b1 : 1 + α * t ≤ u * (1 + α + α * K) := by
      have a1 : α * Real.log u ≤ α * u := mul_le_mul_of_nonneg_left hLu hα.le
      have a2 : α * I ≤ α * K := mul_le_mul_of_nonneg_left hI.2 hα.le
      have a3 : α * K ≤ u * (α * K) := le_mul_of_one_le_left hαK hu1
      rw [e2]
      nlinarith
    have b2 : u ≤ (1 + α * t) * (1 + α * K) := by
      have a1 : 0 ≤ α * Real.log u := mul_nonneg hα.le hL0
      have a2 : -(α * K) ≤ α * I := by
        have := mul_le_mul_of_nonneg_left hI.1 hα.le
        linarith
      have a3 : α * K ≤ (1 + α * t) * (α * K) := le_mul_of_one_le_left hαK hv1
      nlinarith
    have c1 : Real.log (1 + α * t) ≤ Real.log u + Real.log (1 + α + α * K) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) b1
    have c2 : Real.log u ≤ Real.log (1 + α * t) + Real.log (1 + α * K) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) b2
    have d1 : 0 ≤ Real.log (1 + α + α * K) := Real.log_nonneg (by linarith)
    have d2 : 0 ≤ Real.log (1 + α * K) := Real.log_nonneg (by linarith)
    rw [e4, abs_le]
    constructor <;> linarith [hI.1, hI.2]
  · intro t ht
    have hm := gmemo t ht
    refine ⟨hm.1.ne', ?_⟩
    have := hαy t
    linarith

end OMA.P_mo_382305

theorem OMA.solution : type_of% @OMA.S_mo_382305.main := by
  intro h hh
  have h1 : ∀ᶠ z in nhds (0 : ℝ), ContinuousAt h z :=
    hh.eventually_analyticAt.mono fun z hz => hz.continuousAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hc0 : ContinuousOn h (Set.Icc (-(ρ / 2)) (ρ / 2)) := fun z hz =>
    (hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hz.1, hz.2])).continuousWithinAt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
  have hM : (1 : ℝ) ≤ |M0| + 1 := by linarith [abs_nonneg M0]
  have hMpos : (0 : ℝ) < |M0| + 1 := by linarith
  have hδ : 0 < min (ρ / 2) (1 / (4 * (|M0| + 1))) := lt_min (by linarith) (by positivity)
  have hδ1 : min (ρ / 2) (1 / (4 * (|M0| + 1))) ≤ ρ / 2 := min_le_left _ _
  have hδ2 : min (ρ / 2) (1 / (4 * (|M0| + 1))) ≤ 1 / (4 * (|M0| + 1)) := min_le_right _ _
  have hq : 1 / (4 * (|M0| + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hq2 : 1 / (4 * (|M0| + 1)) * (|M0| + 1) = 1 / 4 := by
    field_simp
  have hδM : min (ρ / 2) (1 / (4 * (|M0| + 1))) * (|M0| + 1) ≤ 1 / 4 := by
    rw [← hq2]
    exact mul_le_mul_of_nonneg_right hδ2 hMpos.le
  refine ⟨min (ρ / 2) (1 / (4 * (|M0| + 1))), hδ, fun α hα hαδ => ?_⟩
  intro sol
  exact OMA.P_mo_382305.core h _ (|M0| + 1) hδ (hδ2.trans hq) hM hδM
    (hc0.mono (Set.Icc_subset_Icc (by linarith) hδ1))
    (fun x hx => by
      have := hM0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M0]) α hα hαδ
