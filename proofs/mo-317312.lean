import OMAStatements.S_mo_317312
import Mathlib

open OMA.S_mo_317312

private lemma isLocalMinOn_iff_zero_mem_constrainedSubdiff {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hf : ConvexOn ℝ C f) :
    IsLocalMinOn f C x ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x := by
  constructor
  · intro hmin y hy
    rw [inner_zero_left, add_zero]
    by_cases hyx : y = x
    · subst hyx; exact le_rfl
    · rw [IsLocalMinOn, IsMinFilter] at hmin
      change {y | f x ≤ f y} ∈ nhdsWithin x C at hmin
      rw [Metric.mem_nhdsWithin_iff] at hmin
      obtain ⟨δ, hδ, hball⟩ := hmin
      have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      set t : ℝ := min (1 / 2) (δ / (2 * ‖y - x‖))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_δ : t ≤ δ / (2 * ‖y - x‖) := min_le_right _ _
      have h1t_nonneg : 0 ≤ 1 - t := by linarith
      set z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • y
      have hzC : z ∈ C := hf.1 hx hy h1t_nonneg (le_of_lt ht_pos) (by ring)
      have hzx : z - x = t • (y - x) := by
        simp only [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hdist : dist z x < δ := by
        rw [dist_eq_norm, hzx, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have h1 : t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ht_le_δ (le_of_lt hnorm)
        have h2 : (δ / (2 * ‖y - x‖)) * ‖y - x‖ = δ / 2 := by
          field_simp [ne_of_gt hnorm]
        linarith
      have hfxz : f x ≤ f z := hball ⟨hdist, hzC⟩
      have hconv : f z ≤ (1 - t) * f x + t * f y :=
        hf.2 hx hy h1t_nonneg (le_of_lt ht_pos) (by ring)
      have hmul : t * f x ≤ t * f y := by linarith
      exact le_of_mul_le_mul_left hmul ht_pos
  · intro h0
    rw [IsLocalMinOn, IsMinFilter]
    exact Filter.Eventually.mono self_mem_nhdsWithin fun y hy => by
      have h := h0 y hy
      rwa [inner_zero_left, add_zero] at h

private lemma zero_le_secondSubderiv_of_mem_constrainedSubdiff {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g d : EuclideanSpace ℝ (Fin n)} (hg : g ∈ constrainedSubdiff f C x) :
    (0 : EReal) ≤ secondSubderiv f C x g d := by
  rw [secondSubderiv, Filter.liminf_eq]
  apply le_sSup
  have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
      (nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
        Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C},
      0 < p.1 := by
    apply Filter.Eventually.filter_mono inf_le_left
    exact Filter.eventually_prod_iff.mpr
      ⟨fun t => 0 < t, self_mem_nhdsWithin, fun _ => True, Filter.Eventually.of_forall fun _ => trivial,
        fun {_} ht {_} _ => ht⟩
  have h2 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
      (nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
        Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C},
      x + p.1 • p.2 ∈ C := by
    apply Filter.Eventually.filter_mono inf_le_right
    exact Filter.eventually_principal.mpr fun _ hp => hp
  filter_upwards [h1, h2] with p hp1 hp2
  have hsub := hg (x + p.1 • p.2) hp2
  rw [add_sub_cancel_left, inner_smul_right] at hsub
  have hnum : 0 ≤ f (x + p.1 • p.2) - f x - p.1 * inner ℝ g p.2 := by linarith
  have hden : 0 ≤ p.1 ^ 2 / 2 := by positivity
  exact EReal.coe_nonneg.mpr (div_nonneg hnum hden)

private lemma hasQuadraticGrowthOn_iff {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hf : ConvexOn ℝ C f) :
    HasQuadraticGrowthOn f C x ↔
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x ∧
        ∀ d ≠ 0, (0 : EReal) < secondSubderiv f C x 0 d) := by
  constructor
  · rintro ⟨α, hα, δ, hδ, hq⟩
    refine ⟨?_, ?_⟩
    · rw [← isLocalMinOn_iff_zero_mem_constrainedSubdiff hx hf, IsLocalMinOn, IsMinFilter]
      change {y | f x ≤ f y} ∈ nhdsWithin x C
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨δ, hδ, fun y ⟨hyδ, hyC⟩ => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hyδ
      have h := hq y hyC hyδ
      have hsq : 0 ≤ (α / 2) * ‖y - x‖ ^ 2 := by positivity
      show f x ≤ f y
      linarith
    · intro d hd
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      set c : ℝ := α * (‖d‖ / 2) ^ 2
      have hc_pos : 0 < c := by positivity
      have hcle : (c : EReal) ≤ secondSubderiv f C x 0 d := by
        rw [secondSubderiv, Filter.liminf_eq]
        apply le_sSup
        have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
            (nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
              Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C},
            (0 < p.1 ∧ p.1 < δ / (2 * ‖d‖)) ∧ p.2 ∈ Metric.ball d (‖d‖ / 2) := by
          apply Filter.Eventually.filter_mono inf_le_left
          exact Filter.eventually_prod_iff.mpr
            ⟨fun t => 0 < t ∧ t < δ / (2 * ‖d‖),
              Ioo_mem_nhdsGT (by positivity),
              fun v => v ∈ Metric.ball d (‖d‖ / 2),
              Metric.ball_mem_nhds d (by positivity),
              fun {_} ht {_} hv => ⟨ht, hv⟩⟩
        have h2 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
            (nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
              Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C},
            x + p.1 • p.2 ∈ C := by
          apply Filter.Eventually.filter_mono inf_le_right
          exact Filter.eventually_principal.mpr fun _ hp => hp
        filter_upwards [h1, h2] with p ⟨⟨hp1_pos, hp1_lt⟩, hp2_ball⟩ hpC
        rw [Metric.mem_ball, dist_eq_norm] at hp2_ball
        have hp2_lower : ‖d‖ / 2 < ‖p.2‖ := by
          have htri : ‖d‖ ≤ ‖p.2‖ + ‖p.2 - d‖ := by
            calc ‖d‖ = ‖p.2 - (p.2 - d)‖ := by rw [sub_sub_cancel]
              _ ≤ ‖p.2‖ + ‖p.2 - d‖ := norm_sub_le _ _
          linarith
        have hp2_upper : ‖p.2‖ < 3 / 2 * ‖d‖ := by
          have htri : ‖p.2‖ ≤ ‖p.2 - d‖ + ‖d‖ := by
            calc ‖p.2‖ = ‖(p.2 - d) + d‖ := by rw [sub_add_cancel]
              _ ≤ ‖p.2 - d‖ + ‖d‖ := norm_add_le _ _
          linarith
        have hnorm_lt : ‖(x + p.1 • p.2) - x‖ < δ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hp1_pos)]
          have h1 : p.1 * ‖p.2‖ < (δ / (2 * ‖d‖)) * (3 / 2 * ‖d‖) :=
            mul_lt_mul'' hp1_lt hp2_upper (le_of_lt hp1_pos) (norm_nonneg _)
          have h2 : (δ / (2 * ‖d‖)) * (3 / 2 * ‖d‖) = 3 / 4 * δ := by
            field_simp [ne_of_gt hd_pos]
            ring
          linarith
        have hqg := hq (x + p.1 • p.2) hpC hnorm_lt
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hp1_pos)] at hqg
        rw [inner_zero_left, mul_zero, sub_zero]
        apply EReal.coe_le_coe_iff.mpr
        have hden_pos : 0 < p.1 ^ 2 / 2 := by positivity
        rw [le_div_iff₀ hden_pos]
        have hsq_le : (‖d‖ / 2) ^ 2 ≤ ‖p.2‖ ^ 2 := by
          nlinarith [norm_nonneg p.2]
        have hmul : c * (p.1 ^ 2 / 2) ≤ (α / 2) * (p.1 * ‖p.2‖) ^ 2 := by
          dsimp only [c]
          have hαp : 0 ≤ α * p.1 ^ 2 / 2 := by positivity
          have : (α * p.1 ^ 2 / 2) * (‖d‖ / 2) ^ 2 ≤ (α * p.1 ^ 2 / 2) * ‖p.2‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hαp
          linarith [show α * (‖d‖ / 2) ^ 2 * (p.1 ^ 2 / 2) = (α * p.1 ^ 2 / 2) * (‖d‖ / 2) ^ 2 by ring,
            show (α / 2) * (p.1 * ‖p.2‖) ^ 2 = (α * p.1 ^ 2 / 2) * ‖p.2‖ ^ 2 by ring]
        linarith
      exact lt_of_lt_of_le (EReal.coe_pos.mpr hc_pos) hcle
  · rintro ⟨_, hpos⟩
    by_contra hnot
    rw [HasQuadraticGrowthOn] at hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ y ∈ C, ‖y - x‖ < 1 / ((k : ℝ) + 1) ∧
        f y < f x + ((1 / ((k : ℝ) + 1)) / 2) * ‖y - x‖ ^ 2 :=
      fun k => hnot (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
    choose y hyC hynorm hyf using hex
    have hy_ne : ∀ k : ℕ, y k ≠ x := by
      intro k heq
      have h := hyf k
      rw [heq, sub_self, norm_zero] at h
      linarith
    set t : ℕ → ℝ := fun k => ‖y k - x‖
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k => norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne k))
    set u : ℕ → EuclideanSpace ℝ (Fin n) := fun k => (t k)⁻¹ • (y k - x)
    have hu_sphere : ∀ k : ℕ, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro k
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (ht_pos k)))]
      exact inv_mul_cancel₀ (ne_of_gt (ht_pos k))
    obtain ⟨d, hd_mem, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sphere
    have hd_ne : d ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hd_mem
      norm_num at hd_mem
    have ht_tendsto : Filter.Tendsto (t ∘ φ) Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun j => ht_pos (φ j)⟩
      refine squeeze_zero (fun j => le_of_lt (ht_pos (φ j))) (fun j => le_of_lt (hynorm (φ j))) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    set p : ℕ → ℝ × EuclideanSpace ℝ (Fin n) := fun j => (t (φ j), u (φ j))
    have hp_feas : ∀ j : ℕ, x + (p j).1 • (p j).2 = y (φ j) := by
      intro j
      simp only [p, u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (ht_pos (φ j))), one_smul, add_sub_cancel]
    have hp_tendsto : Filter.Tendsto p Filter.atTop
        ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
          Filter.principal {q : ℝ × EuclideanSpace ℝ (Fin n) | x + q.1 • q.2 ∈ C}) := by
      rw [Filter.tendsto_inf]
      refine ⟨ht_tendsto.prodMk hφ_tendsto, ?_⟩
      rw [Filter.tendsto_principal]
      exact Filter.Eventually.of_forall fun j => by
        change x + (p j).1 • (p j).2 ∈ C
        rw [hp_feas j]
        exact hyC (φ j)
    have hle_zero : secondSubderiv f C x 0 d ≤ (0 : EReal) := by
      rw [secondSubderiv, Filter.liminf_eq]
      apply sSup_le
      intro a ha
      by_contra hnot_le
      have ha_pos : (0 : EReal) < a := lt_of_not_ge hnot_le
      have hba : ∃ b : ℝ, 0 < b ∧ (b : EReal) ≤ a := by
        cases a with
        | bot => exact absurd ha_pos (not_lt_of_ge bot_le)
        | top => exact ⟨1, one_pos, le_top⟩
        | coe r => exact ⟨r, EReal.coe_pos.mp ha_pos, le_rfl⟩
      obtain ⟨b, hb_pos, hba⟩ := hba
      have hev1 : ∀ᶠ j in Filter.atTop,
          (b : EReal) ≤ (((f (x + (p j).1 • (p j).2) - f x - (p j).1 * inner ℝ 0 (p j).2) /
            ((p j).1 ^ 2 / 2) : ℝ) : EReal) := by
        filter_upwards [hp_tendsto.eventually ha] with j hj
        exact le_trans hba hj
      have hev2 : ∀ᶠ j : ℕ in Filter.atTop, (1 : ℝ) / ((φ j : ℝ) + 1) < b :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
          (Iio_mem_nhds hb_pos)
      obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
      rw [hp_feas j, inner_zero_left, mul_zero, sub_zero, EReal.coe_le_coe_iff] at hj1
      have hden_pos : 0 < (p j).1 ^ 2 / 2 := by
        have := ht_pos (φ j)
        positivity
      rw [le_div_iff₀ hden_pos] at hj1
      have hlt := hyf (φ j)
      have hmul_lt : (1 / ((φ j : ℝ) + 1)) * ((p j).1 ^ 2 / 2) < b * ((p j).1 ^ 2 / 2) :=
        mul_lt_mul_of_pos_right hj2 hden_pos
      change f (y (φ j)) < f x + ((1 / ((φ j : ℝ) + 1)) / 2) * (p j).1 ^ 2 at hlt
      linarith
    exact not_lt_of_ge hle_zero (hpos d hd_ne)

theorem OMA.solution : type_of% @OMA.S_mo_317312.main := by
  intro n C f x hx hf
  refine ⟨isLocalMinOn_iff_zero_mem_constrainedSubdiff hx hf,
    fun g hg d => zero_le_secondSubderiv_of_mem_constrainedSubdiff hg,
    hasQuadraticGrowthOn_iff hx hf⟩
