import OMAReductions.R_mo_410413_R1
import Mathlib

namespace Mo410413H1

open OMA.S_mo_410413 Set Filter
open scoped Topology

private lemma clock_of_strictMono_deriv (φ φ' : ℝ → ℝ)
    (hφ : ∀ s ∈ ray, HasDerivAt φ (φ' s) s)
    (hφ'_pos : ∀ s ∈ ray, 0 < φ' s)
    (hφ'_cont : ContinuousOn φ' ray) :
    ∃ (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      J = φ '' ray ∧ Convex ℝ J ∧ clock J w e ∧ ∀ t ∈ J, φ (e t) = t := by
  classical
  have hφ_cont : ContinuousOn φ ray := fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn φ ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hφ_cont
    intro s hs
    have hs' : s ∈ ray := by simpa [interior_Ioi] using hs
    rw [(hφ s hs').deriv]
    exact hφ'_pos s hs'
  let J : Set ℝ := φ '' ray
  have hJ_conv : Convex ℝ J :=
    (isPreconnected_Ioi.image φ hφ_cont).convex
  have hJ_open : IsOpen J := by
    rw [Metric.isOpen_iff]
    rintro t ⟨s, hs, rfl⟩
    have hs_pos : 0 < s := hs
    let s₁ : ℝ := s / 2
    let s₂ : ℝ := 2 * s
    have hs₁ : s₁ ∈ ray := by change 0 < s / 2; linarith
    have hs₂ : s₂ ∈ ray := by change 0 < 2 * s; linarith
    have hlt1 : φ s₁ < φ s := hφ_mono hs₁ hs (by dsimp [s₁]; linarith)
    have hlt2 : φ s < φ s₂ := hφ_mono hs hs₂ (by dsimp [s₂]; linarith)
    let δ : ℝ := min (φ s - φ s₁) (φ s₂ - φ s)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hy1 : φ s₁ ≤ y := by linarith [min_le_left (φ s - φ s₁) (φ s₂ - φ s)]
    have hy2 : y ≤ φ s₂ := by linarith [min_le_right (φ s - φ s₁) (φ s₂ - φ s)]
    have hsub : Icc s₁ s₂ ⊆ ray := fun x hx => lt_of_lt_of_le hs₁ hx.1
    have hmem : y ∈ φ '' Icc s₁ s₂ :=
      intermediate_value_Icc (by dsimp [s₁, s₂]; linarith) (hφ_cont.mono hsub) ⟨hy1, hy2⟩
    rcases hmem with ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, rfl⟩
  let invφ : ℝ → ℝ := Function.invFunOn φ ray
  have hleft : ∀ s ∈ ray, invφ (φ s) = s := by
    intro s hs
    have hmem : φ s ∈ J := ⟨s, hs, rfl⟩
    have h1 : invφ (φ s) ∈ ray := Function.invFunOn_mem hmem
    have h2 : φ (invφ (φ s)) = φ s := Function.invFunOn_eq hmem
    exact hφ_mono.injOn h1 hs h2
  have hright : ∀ t ∈ J, φ (invφ t) = t := fun t ht => Function.invFunOn_eq ht
  have hmaps : MapsTo invφ J ray := fun t ht => Function.invFunOn_mem ht
  have hinv_cont : ContinuousOn invφ J := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let s : ℝ := invφ t
    have hs : s ∈ ray := hmaps ht
    have hφs : φ s = t := hright t ht
    let s₁ : ℝ := max (s / 2) (s - ε / 2)
    let s₂ : ℝ := s + ε / 2
    have hs₁ : s₁ ∈ ray := lt_of_lt_of_le (by change 0 < s / 2; linarith [hs.out]) (le_max_left _ _)
    have hs₂ : s₂ ∈ ray := by change 0 < s + ε / 2; linarith [hs.out]
    have hs₁_lt : s₁ < s := max_lt (by linarith [hs.out]) (by linarith)
    have hs₂_gt : s < s₂ := by dsimp [s₂]; linarith
    have hlt1 : φ s₁ < t := by rw [← hφs]; exact hφ_mono hs₁ hs hs₁_lt
    have hlt2 : t < φ s₂ := by rw [← hφs]; exact hφ_mono hs hs₂ hs₂_gt
    let δ : ℝ := min (t - φ s₁) (φ s₂ - t)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    rw [Real.dist_eq, abs_lt] at hyd
    have hy_gt : φ s₁ < y := by linarith [min_le_left (t - φ s₁) (φ s₂ - t)]
    have hy_lt : y < φ s₂ := by linarith [min_le_right (t - φ s₁) (φ s₂ - t)]
    have hinv_y : invφ y ∈ ray := hmaps hy
    have h1 : s₁ < invφ y := by
      by_contra! hle
      have := hφ_mono.monotoneOn hinv_y hs₁ hle
      rw [hright y hy] at this
      linarith
    have h2 : invφ y < s₂ := by
      by_contra! hle
      have := hφ_mono.monotoneOn hs₂ hinv_y hle
      rw [hright y hy] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    dsimp [s, s₁, s₂] at h1 h2 ⊢
    constructor
    · linarith [le_max_right (invφ t / 2) (invφ t - ε / 2)]
    · linarith
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := invφ
      invFun := φ
      source := J
      target := ray
      map_source' := hmaps
      map_target' := fun s hs => ⟨s, hs, rfl⟩
      left_inv' := fun t ht => hright t ht
      right_inv' := fun s hs => hleft s hs
      open_source := hJ_open
      open_target := isOpen_Ioi
      continuousOn_toFun := hinv_cont
      continuousOn_invFun := hφ_cont }
  let w : ℝ → ℝ := fun t => (φ' (e t))⁻¹
  have hderiv_e : ∀ t ∈ J, 0 < w t ∧ HasDerivAt e (w t) t := by
    intro t ht
    have het : e t ∈ ray := hmaps ht
    have hwpos : 0 < w t := inv_pos.mpr (hφ'_pos (e t) het)
    have hcont_at : ContinuousAt e t := e.continuousAt ht
    have hinv_ev : ∀ᶠ z in 𝓝 t, φ (e z) = z := by
      filter_upwards [hJ_open.mem_nhds ht] with z hz
      exact hright z hz
    have hd : HasDerivAt e (w t) t :=
      HasDerivAt.of_local_left_inverse hcont_at (hφ (e t) het) (ne_of_gt (hφ'_pos (e t) het)) hinv_ev
    exact ⟨hwpos, hd⟩
  have hw_cont : ContinuousOn w J := by
    apply ContinuousOn.inv₀
    · exact hφ'_cont.comp e.continuousOn hmaps
    · intro t ht; exact ne_of_gt (hφ'_pos (e t) (hmaps ht))
  have hftc : ∃ t₀ ∈ J, ∀ t ∈ J, e t = e t₀ + ∫ y in t₀..t, w y := by
    refine ⟨φ 1, ⟨1, by norm_num, rfl⟩, fun t ht => ?_⟩
    have hu : uIcc (φ 1) t ⊆ J := hJ_conv.ordConnected.uIcc_subset ⟨1, by norm_num, rfl⟩ ht
    have hint : IntervalIntegrable w MeasureTheory.volume (φ 1) t :=
      (hw_cont.mono hu).intervalIntegrable
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => (hderiv_e y (hu hy)).2) hint
    linarith
  exact ⟨J, w, e, rfl, hJ_conv, ⟨rfl, rfl, hw_cont, hderiv_e, hftc⟩, hright⟩

theorem normal_form (g : ℝ → ℝ) (hg : ∀ s ∈ ray, positiveSecond g s) :
    ∃ (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      Convex ℝ J ∧ clock J w e ∧ height J (g ∘ e) := by
  have hdg : ∀ s ∈ ray, HasDerivAt g (deriv g s) s := fun s hs => by
    obtain ⟨a, _, ha, _, _⟩ := hg s hs
    rwa [ha.deriv]
  have hdg' : ∀ s ∈ ray, ∃ b : ℝ, 0 < b ∧ HasDerivAt (deriv g) b s := fun s hs => by
    obtain ⟨_, b, _, hb, hbpos⟩ := hg s hs
    exact ⟨b, hbpos, hb⟩
  have hcont_g : ContinuousOn g ray := fun s hs => (hdg s hs).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn (deriv g) ray := fun s hs => by
    obtain ⟨_, _, hb⟩ := hdg' s hs
    exact hb.continuousAt.continuousWithinAt
  have hmono_g' : StrictMonoOn (deriv g) ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont_g'
    intro s hs
    have hs' : s ∈ ray := by simpa [interior_Ioi] using hs
    obtain ⟨b, hbpos, hb⟩ := hdg' s hs'
    rwa [hb.deriv]
  by_cases hpos : ∀ s ∈ ray, 0 < deriv g s
  · obtain ⟨J, w, e, _, hconv, hclk, hright⟩ :=
      clock_of_strictMono_deriv g (deriv g) hdg hpos hcont_g'
    exact ⟨J, w, e, hconv, hclk, Or.inl hright⟩
  · by_cases hneg : ∀ s ∈ ray, deriv g s < 0
    · obtain ⟨J, w, e, _, hconv, hclk, hright⟩ :=
        clock_of_strictMono_deriv (fun s => -g s) (fun s => -deriv g s)
          (fun s hs => (hdg s hs).neg) (fun s hs => neg_pos.mpr (hneg s hs)) hcont_g'.neg
      refine ⟨J, w, e, hconv, hclk, Or.inr (Or.inl fun t ht => ?_)⟩
      have := hright t ht
      dsimp at this ⊢
      linarith
    · -- Interior minimum s₀ ∈ ray with deriv g s₀ = 0
      push Not at hpos hneg
      obtain ⟨s₁, hs₁, hle1⟩ := hpos
      obtain ⟨s₂, hs₂, hge2⟩ := hneg
      have hs₀_ex : ∃ s₀ ∈ ray, deriv g s₀ = 0 := by
        by_cases h12 : s₁ ≤ s₂
        · have hsub : Icc s₁ s₂ ⊆ ray := fun x hx => lt_of_lt_of_le hs₁ hx.1
          obtain ⟨s₀, hs₀, heq⟩ := intermediate_value_Icc h12 (hcont_g'.mono hsub) ⟨hle1, hge2⟩
          exact ⟨s₀, hsub hs₀, heq⟩
        · have hlt : s₂ < s₁ := lt_of_not_ge h12
          have := hmono_g' hs₂ hs₁ hlt
          linarith
      obtain ⟨s₀, hs₀, hderiv0⟩ := hs₀_ex
      obtain ⟨b₀, hb₀pos, hb₀⟩ := hdg' s₀ hs₀
      let m : ℝ := g s₀
      have hg_pos : ∀ s ∈ ray, s ≠ s₀ → 0 < g s - m := by
        intro s hs hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- s < s₀: deriv g < 0 on Ioo s s₀
          have hsub : Icc s s₀ ⊆ ray := fun x hx => lt_of_lt_of_le hs hx.1
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
            (hcont_g.mono hsub) (fun x hx => hdg x (hsub (Ioo_subset_Icc_self hx)))
          have hc_lt : deriv g c < 0 := by
            rw [← hderiv0]; exact hmono_g' (hsub (Ioo_subset_Icc_self hc)) hs₀ hc.2
          have : (g s₀ - g s) / (s₀ - s) < 0 := by rw [← hslope]; exact hc_lt
          have hden : 0 < s₀ - s := by linarith
          have hnum : g s₀ - g s < 0 := by
            have heq : g s₀ - g s = (s₀ - s) * ((g s₀ - g s) / (s₀ - s)) := by field_simp
            nlinarith
          dsimp [m]; linarith
        · -- s₀ < s: deriv g > 0 on Ioo s₀ s
          have hsub : Icc s₀ s ⊆ ray := fun x hx => lt_of_lt_of_le hs₀ hx.1
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
            (hcont_g.mono hsub) (fun x hx => hdg x (hsub (Ioo_subset_Icc_self hx)))
          have hc_gt : 0 < deriv g c := by
            rw [← hderiv0]; exact hmono_g' hs₀ (hsub (Ioo_subset_Icc_self hc)) hc.1
          have : 0 < (g s - g s₀) / (s - s₀) := by rw [← hslope]; exact hc_gt
          have hden : 0 < s - s₀ := by linarith
          have hnum : 0 < g s - g s₀ := by
            have heq : g s - g s₀ = (s - s₀) * ((g s - g s₀) / (s - s₀)) := by field_simp
            nlinarith
          dsimp [m]; linarith
      let φ : ℝ → ℝ := fun s => if s₀ ≤ s then Real.sqrt (g s - m) else -Real.sqrt (g s - m)
      let φ' : ℝ → ℝ := fun s => if s = s₀ then Real.sqrt (b₀ / 2) else deriv g s / (2 * φ s)
      have hφ_sq : ∀ s ∈ ray, g s = m + (φ s) ^ 2 := by
        intro s hs
        by_cases h : s = s₀
        · subst h; simp [φ, m]
        · have hpos' : 0 ≤ g s - m := (hg_pos s hs h).le
          dsimp [φ]
          split_ifs <;> simp [Real.sq_sqrt hpos', m]
      have hφ_pos_right : ∀ s ∈ ray, s₀ < s → 0 < φ s := fun s hs hgt => by
        simp only [φ, hgt.le, ↓reduceIte]
        exact Real.sqrt_pos.mpr (hg_pos s hs (ne_of_gt hgt))
      have hφ_neg_left : ∀ s ∈ ray, s < s₀ → φ s < 0 := fun s hs hlt => by
        simp only [φ, not_le.mpr hlt, ↓reduceIte]
        exact neg_neg_of_pos (Real.sqrt_pos.mpr (hg_pos s hs (ne_of_lt hlt)))
      -- Ratio (g s - m) / (s - s₀)^2 → b₀ / 2 as s → s₀ (Cauchy MVT!)
      have hratio : Tendsto (fun s => (g s - m) / (s - s₀) ^ 2) (𝓝[≠] s₀) (𝓝 (b₀ / 2)) := by
        have hslope_g' : Tendsto (fun c => deriv g c / (c - s₀)) (𝓝[≠] s₀) (𝓝 b₀) :=
          (hasDerivAt_iff_tendsto_slope.mp hb₀).congr (fun c => by simp [slope_def_field, hderiv0])
        have hhalf : Tendsto (fun c => deriv g c / (2 * (c - s₀))) (𝓝[≠] s₀) (𝓝 (b₀ / 2)) := by
          have := hslope_g'.div_const 2
          simpa [div_div, mul_comm] using this
        rw [Metric.tendsto_nhdsWithin_nhds] at hhalf ⊢
        intro ε hε
        obtain ⟨δ, hδ, hδ_prop⟩ := hhalf ε hε
        refine ⟨min δ s₀, lt_min hδ hs₀, fun s hs_ne hs_dist => ?_⟩
        have hs_mem : s ∈ ray := by
          rw [Real.dist_eq, abs_lt] at hs_dist
          change 0 < s
          linarith [min_le_right δ s₀]
        have hs_lt_δ : |s - s₀| < δ := by
          rw [Real.dist_eq] at hs_dist
          exact lt_of_lt_of_le hs_dist (min_le_left δ s₀)
        have h_cauchy : ∃ c, |c - s₀| < |s - s₀| ∧ c ≠ s₀ ∧
            (g s - m) / (s - s₀) ^ 2 = deriv g c / (2 * (c - s₀)) := by
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · have hsub : Icc s s₀ ⊆ ray := fun x hx => lt_of_lt_of_le hs_mem hx.1
            have hf2_d : ∀ x ∈ Ioo s s₀, HasDerivAt (fun t => (t - s₀) ^ 2) (2 * (x - s₀)) x := by
              intro x _
              have h1 := ((hasDerivAt_id x).sub_const s₀).fun_pow 2
              simpa [mul_one, pow_one] using h1
            obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
              (fun t => g t - m) (deriv g) hlt
              ((hcont_g.mono hsub).sub continuousOn_const)
              (fun x hx => (hdg x (hsub (Ioo_subset_Icc_self hx))).sub_const m)
              (fun t => (t - s₀) ^ 2) (fun x => 2 * (x - s₀))
              (by fun_prop) hf2_d
            have hcs : c ≠ s₀ := ne_of_lt hc.2
            have hden1 : (s - s₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs_ne)
            have hden2 : 2 * (c - s₀) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hcs)
            refine ⟨c, ?_, hcs, ?_⟩
            · rw [abs_of_neg (by linarith [hc.2]), abs_of_neg (by linarith)]; linarith [hc.1]
            · simp only [m, sub_self, zero_pow two_ne_zero, zero_sub] at heq
              rw [div_eq_div_iff hden1 hden2]
              linarith
          · have hsub : Icc s₀ s ⊆ ray := fun x hx => lt_of_lt_of_le hs₀ hx.1
            have hf2_d : ∀ x ∈ Ioo s₀ s, HasDerivAt (fun t => (t - s₀) ^ 2) (2 * (x - s₀)) x := by
              intro x _
              have h1 := ((hasDerivAt_id x).sub_const s₀).fun_pow 2
              simpa [mul_one, pow_one] using h1
            obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
              (fun t => g t - m) (deriv g) hgt
              ((hcont_g.mono hsub).sub continuousOn_const)
              (fun x hx => (hdg x (hsub (Ioo_subset_Icc_self hx))).sub_const m)
              (fun t => (t - s₀) ^ 2) (fun x => 2 * (x - s₀))
              (by fun_prop) hf2_d
            have hcs : c ≠ s₀ := ne_of_gt hc.1
            have hden1 : (s - s₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs_ne)
            have hden2 : 2 * (c - s₀) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hcs)
            refine ⟨c, ?_, hcs, ?_⟩
            · rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith)]; linarith [hc.2]
            · simp only [m, sub_self, zero_pow two_ne_zero, sub_zero] at heq
              rw [div_eq_div_iff hden1 hden2]
              linarith
        obtain ⟨c, hc_abs, hc_ne, hc_eq⟩ := h_cauchy
        rw [hc_eq]
        exact hδ_prop hc_ne (by rw [Real.dist_eq]; linarith)
      have hφ_slope : Tendsto (fun s => φ s / (s - s₀)) (𝓝[≠] s₀) (𝓝 (Real.sqrt (b₀ / 2))) := by
        have hsqrt := (Real.continuous_sqrt.tendsto (b₀ / 2)).comp hratio
        apply hsqrt.congr'
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs₀)] with s hs_ne hs_mem
        change Real.sqrt ((g s - m) / (s - s₀) ^ 2) = φ s / (s - s₀)
        rw [Real.sqrt_div (hg_pos s hs_mem hs_ne).le, Real.sqrt_sq_eq_abs]
        rcases lt_or_gt_of_ne hs_ne with hlt | hgt
        · simp only [φ, not_le.mpr hlt, ↓reduceIte]
          rw [abs_of_neg (by linarith : s - s₀ < 0), div_neg, neg_div]
        · simp only [φ, hgt.le, ↓reduceIte]
          rw [abs_of_pos (by linarith : 0 < s - s₀)]
      have hφ_deriv : ∀ s ∈ ray, HasDerivAt φ (φ' s) s := by
        intro s hs
        by_cases hss₀ : s = s₀
        · subst s
          simp only [φ', ↓reduceIte]
          rw [hasDerivAt_iff_tendsto_slope]
          have hφ0 : φ s₀ = 0 := by simp [φ, m]
          exact hφ_slope.congr (fun x => by simp [slope_def_field, hφ0])
        · simp only [φ', hss₀, ↓reduceIte]
          have hgm_pos : 0 < g s - m := hg_pos s hs hss₀
          have hsq : HasDerivAt (fun x => Real.sqrt (g x - m))
              (deriv g s / (2 * Real.sqrt (g s - m))) s := by
            have h1 := ((hdg s hs).sub_const m).sqrt (ne_of_gt hgm_pos)
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
          rcases lt_or_gt_of_ne hss₀ with hlt | hgt
          · have hev : φ =ᶠ[𝓝 s] fun x => -Real.sqrt (g x - m) := by
              filter_upwards [Iio_mem_nhds hlt] with x hx
              simp [φ, not_le.mpr hx.out]
            have hneg_sq : HasDerivAt (fun x => -Real.sqrt (g x - m))
                (-(deriv g s / (2 * Real.sqrt (g s - m)))) s := hsq.neg
            have hneg_sq' := hneg_sq.congr_of_eventuallyEq hev
            have hval : -(deriv g s / (2 * Real.sqrt (g s - m))) = deriv g s / (2 * φ s) := by
              simp only [φ, not_le.mpr hlt, ↓reduceIte]; ring
            rwa [hval] at hneg_sq'
          · have hev : φ =ᶠ[𝓝 s] fun x => Real.sqrt (g x - m) := by
              filter_upwards [Ioi_mem_nhds hgt] with x hx
              simp [φ, hx.out.le]
            have hpos_sq := hsq.congr_of_eventuallyEq hev
            have hval : deriv g s / (2 * Real.sqrt (g s - m)) = deriv g s / (2 * φ s) := by
              simp only [φ, hgt.le, ↓reduceIte]
            rwa [hval] at hpos_sq
      have hφ'_pos : ∀ s ∈ ray, 0 < φ' s := by
        intro s hs
        by_cases hss₀ : s = s₀
        · subst hss₀; simp only [φ', ↓reduceIte]; exact Real.sqrt_pos.mpr (by linarith)
        · simp only [φ', hss₀, ↓reduceIte]
          rcases lt_or_gt_of_ne hss₀ with hlt | hgt
          · have hd_neg : deriv g s < 0 := by rw [← hderiv0]; exact hmono_g' hs hs₀ hlt
            exact div_pos_of_neg_of_neg hd_neg (mul_neg_of_pos_of_neg two_pos (hφ_neg_left s hs hlt))
          · have hd_pos : 0 < deriv g s := by rw [← hderiv0]; exact hmono_g' hs₀ hs hgt
            exact div_pos hd_pos (mul_pos two_pos (hφ_pos_right s hs hgt))
      have hφ'_cont : ContinuousOn φ' ray := by
        intro s hs
        by_cases hss₀ : s = s₀
        · subst s
          apply ContinuousAt.continuousWithinAt
          have h1 : Tendsto (fun x => deriv g x / (x - s₀)) (𝓝[≠] s₀) (𝓝 b₀) :=
            (hasDerivAt_iff_tendsto_slope.mp hb₀).congr (fun x => by simp [slope_def_field, hderiv0])
          have h2 : Tendsto (fun x => (deriv g x / (x - s₀)) / (2 * (φ x / (x - s₀))))
              (𝓝[≠] s₀) (𝓝 (b₀ / (2 * Real.sqrt (b₀ / 2)))) :=
            h1.div (hφ_slope.const_mul 2) (by positivity)
          have hval : b₀ / (2 * Real.sqrt (b₀ / 2)) = Real.sqrt (b₀ / 2) := by
            have hpos_rt : 0 < Real.sqrt (b₀ / 2) := Real.sqrt_pos.mpr (by linarith)
            rw [div_eq_iff (by positivity)]
            calc b₀ = 2 * (b₀ / 2) := by ring
              _ = 2 * (Real.sqrt (b₀ / 2) * Real.sqrt (b₀ / 2)) := by rw [Real.mul_self_sqrt (by linarith)]
              _ = Real.sqrt (b₀ / 2) * (2 * Real.sqrt (b₀ / 2)) := by ring
          rw [hval] at h2
          have h3 : Tendsto φ' (𝓝[≠] s₀) (𝓝 (φ' s₀)) := by
            simp only [φ', ↓reduceIte]
            apply h2.congr'
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hne : x ≠ s₀ := hx
            have hsub_ne : x - s₀ ≠ 0 := sub_ne_zero.mpr hne
            rw [if_neg hne]
            field_simp
          exact continuousAt_iff_punctured_nhds.mpr h3
        · -- Continuous at s ≠ s₀
          have hev : φ' =ᶠ[𝓝 s] fun x => deriv g x / (2 * φ x) := by
            filter_upwards [compl_singleton_mem_nhds hss₀] with x hx
            exact if_neg hx
          have hcont_at : ContinuousAt (fun x => deriv g x / (2 * φ x)) s := by
            have h1 : ContinuousAt (deriv g) s := (hcont_g' s hs).continuousAt (isOpen_Ioi.mem_nhds hs)
            have h2 : ContinuousAt φ s := (hφ_deriv s hs).continuousAt
            have hφ_ne : 2 * φ s ≠ 0 := by
              rcases lt_or_gt_of_ne hss₀ with hlt | hgt
              · linarith [hφ_neg_left s hs hlt]
              · linarith [hφ_pos_right s hs hgt]
            exact h1.div (continuousAt_const.mul h2) hφ_ne
          exact (hcont_at.congr hev.symm).continuousWithinAt
      obtain ⟨J, w, e, hJ_eq, hconv, hclk, hright⟩ :=
        clock_of_strictMono_deriv φ φ' hφ_deriv hφ'_pos hφ'_cont
      refine ⟨J, w, e, hconv, hclk, Or.inr (Or.inr ⟨?_, m, fun t ht => ?_⟩)⟩
      · rw [hJ_eq]
        exact ⟨s₀, hs₀, by simp [φ, m]⟩
      · have het : e t ∈ ray := by rw [← hclk.2.1]; exact e.map_source (by rwa [hclk.1])
        change g (e t) = m + t ^ 2
        rw [hφ_sq (e t) het, hright t ht]

end Mo410413H1

theorem OMA.solution : OMA.R_mo_410413_R1.H1 :=
  Mo410413H1.normal_form
