import OMAStatements.S_mo_314024

open OMA.S_mo_314024

private lemma fenchel_moreau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → EReal)
    (hbot : ∀ p, L p ≠ ⊥)
    (hlsc : LowerSemicontinuous L)
    (hconv : ∀ p q : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      L (a • p + b • q) ≤ (a : EReal) * L p + (b : EReal) * L q)
    (p : E) :
    L p = ⨆ f : StrongDual ℝ E, (f p : EReal) - ⨆ q : E, (f q : EReal) - L q := by
  let Lstar : StrongDual ℝ E → EReal := fun f => ⨆ q : E, (f q : EReal) - L q
  change L p = ⨆ f : StrongDual ℝ E, (f p : EReal) - Lstar f
  apply le_antisymm _ (iSup_le fun f => ?_)
  swap
  · cases hLp : L p with
    | bot => exact absurd hLp (hbot p)
    | top => exact le_top
    | coe r =>
      have hge : ((f p - r : ℝ) : EReal) ≤ Lstar f := by
        have h1 : (f p : EReal) - L p ≤ Lstar f := le_iSup (fun q => (f q : EReal) - L q) p
        rwa [hLp, ← EReal.coe_sub] at h1
      cases hS : Lstar f with
      | bot =>
        rw [hS] at hge
        exact absurd hge (not_le_of_gt (EReal.bot_lt_coe _))
      | top =>
        rw [EReal.sub_top]
        exact bot_le
      | coe s =>
        rw [hS, EReal.coe_le_coe_iff] at hge
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  by_cases hall : ∀ q : E, L q = ⊤
  · have hzero : Lstar 0 = ⊥ := by
      refine le_antisymm (iSup_le fun q => ?_) bot_le
      rw [hall q, EReal.sub_top]
    have htop : (⊤ : EReal) ≤ ⨆ f : StrongDual ℝ E, (f p : EReal) - Lstar f := by
      refine le_trans ?_ (le_iSup (fun f : StrongDual ℝ E => (f p : EReal) - Lstar f) 0)
      rw [hzero, zero_apply, EReal.coe_sub_bot]
    exact le_top.trans htop
  push Not at hall
  obtain ⟨q₀, hq₀_top⟩ := hall
  have hq₀_real : ∃ r₀ : ℝ, L q₀ = (r₀ : EReal) := by
    cases h : L q₀ with
    | bot => exact absurd h (hbot q₀)
    | top => exact absurd h hq₀_top
    | coe r₀ => exact ⟨r₀, rfl⟩
  obtain ⟨r₀, hr₀⟩ := hq₀_real
  let epi : Set (E × ℝ) := {z : E × ℝ | L z.1 ≤ (z.2 : EReal)}
  have hepi_conv : Convex ℝ epi := by
    rintro ⟨x, s⟩ hxs ⟨y, t⟩ hyt a b ha hb hab
    change L (a • x + b • y) ≤ ((a * s + b * t : ℝ) : EReal)
    have hx : ∃ rx : ℝ, L x = (rx : EReal) ∧ rx ≤ s := by
      cases hLx : L x with
      | bot => exact absurd hLx (hbot x)
      | top =>
        change L x ≤ (s : EReal) at hxs
        rw [hLx] at hxs
        exact absurd hxs (not_le_of_gt (EReal.coe_lt_top s))
      | coe rx =>
        change L x ≤ (s : EReal) at hxs
        rw [hLx, EReal.coe_le_coe_iff] at hxs
        exact ⟨rx, rfl, hxs⟩
    have hy : ∃ ry : ℝ, L y = (ry : EReal) ∧ ry ≤ t := by
      cases hLy : L y with
      | bot => exact absurd hLy (hbot y)
      | top =>
        change L y ≤ (t : EReal) at hyt
        rw [hLy] at hyt
        exact absurd hyt (not_le_of_gt (EReal.coe_lt_top t))
      | coe ry =>
        change L y ≤ (t : EReal) at hyt
        rw [hLy, EReal.coe_le_coe_iff] at hyt
        exact ⟨ry, rfl, hyt⟩
    obtain ⟨rx, hLx, hrx⟩ := hx
    obtain ⟨ry, hLy, hry⟩ := hy
    calc L (a • x + b • y)
      _ ≤ (a : EReal) * L x + (b : EReal) * L y := hconv x y a b ha hb hab
      _ = ((a * rx + b * ry : ℝ) : EReal) := by
        rw [hLx, hLy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      _ ≤ ((a * s + b * t : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        nlinarith
  have hepi_closed : IsClosed epi := by
    have h1 : IsClosed {z : E × EReal | L z.1 ≤ z.2} := hlsc.isClosed_epigraph
    exact h1.preimage (continuous_id.prodMap continuous_coe_real_ereal)
  have hΦ_decomp : ∀ (Φ : StrongDual ℝ (E × ℝ)) (q : E) (t : ℝ),
      Φ (q, t) = -((-(Φ.comp (ContinuousLinearMap.inl ℝ E ℝ))) q) + Φ (0, 1) * t := by
    intro Φ q t
    have hsplit : (q, t) = (q, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul]
    simp [mul_comm]
  have hbound : ∃ (g₀ : StrongDual ℝ E) (c₀ : ℝ), ∀ q : E, (g₀ q : EReal) - L q ≤ (c₀ : EReal) := by
    have hnotmem : (q₀, r₀ - 1) ∉ epi := by
      intro hmem
      change L q₀ ≤ ((r₀ - 1 : ℝ) : EReal) at hmem
      rw [hr₀, EReal.coe_le_coe_iff] at hmem
      linarith
    obtain ⟨Φ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed hepi_conv hepi_closed hnotmem
    let f₀ : StrongDual ℝ E := -(Φ.comp (ContinuousLinearMap.inl ℝ E ℝ))
    let α : ℝ := Φ (0, 1)
    have hΦ : ∀ q t, Φ (q, t) = -f₀ q + α * t := hΦ_decomp Φ
    have hq₀_in : (q₀, r₀) ∈ epi := by change L q₀ ≤ (r₀ : EReal); rw [hr₀]
    have h1 := hlt
    have h2 := hgt (q₀, r₀) hq₀_in
    rw [hΦ] at h1 h2
    have hα : 0 < α := by linarith
    refine ⟨α⁻¹ • f₀, -u / α, fun q => ?_⟩
    cases hLq : L q with
    | bot => exact absurd hLq (hbot q)
    | top => rw [EReal.sub_top]; exact bot_le
    | coe r =>
      have hq_in : (q, r) ∈ epi := by change L q ≤ (r : EReal); rw [hLq]
      have h3 := hgt (q, r) hq_in
      rw [hΦ] at h3
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      simp only [smul_apply, smul_eq_mul]
      have h4 : α * (α⁻¹ * f₀ q - r) < α * (-u / α) := by
        have hαne : α ≠ 0 := ne_of_gt hα
        have hlhs : α * (α⁻¹ * f₀ q - r) = f₀ q - α * r := by
          field_simp [hαne]
        have hrhs : α * (-u / α) = -u := by
          field_simp [hαne]
        linarith
      exact le_of_lt (lt_of_mul_lt_mul_left h4 (le_of_lt hα))
  obtain ⟨g₀, c₀, hg₀⟩ := hbound
  by_contra hnotle
  have hlt_sup : (⨆ f : StrongDual ℝ E, (f p : EReal) - Lstar f) < L p := lt_of_not_ge hnotle
  obtain ⟨a, ha_gt, ha_lt⟩ := EReal.exists_between_coe_real hlt_sup
  have hnotmem : (p, a) ∉ epi := by
    intro hmem
    change L p ≤ (a : EReal) at hmem
    exact not_le_of_gt ha_lt hmem
  obtain ⟨Φ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed hepi_conv hepi_closed hnotmem
  let f₀ : StrongDual ℝ E := -(Φ.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let α : ℝ := Φ (0, 1)
  have hΦ : ∀ q t, Φ (q, t) = -f₀ q + α * t := hΦ_decomp Φ
  rw [hΦ] at hlt
  have hα_nonneg : 0 ≤ α := by
    by_contra hα_neg
    push Not at hα_neg
    let t : ℝ := max r₀ ((u + f₀ q₀ - 1) / α)
    have ht1 : r₀ ≤ t := le_max_left _ _
    have ht2 : (u + f₀ q₀ - 1) / α ≤ t := le_max_right _ _
    have ht_in : (q₀, t) ∈ epi := by
      change L q₀ ≤ (t : EReal)
      rw [hr₀, EReal.coe_le_coe_iff]
      exact ht1
    have h3 := hgt (q₀, t) ht_in
    rw [hΦ] at h3
    have h4 : α * t ≤ α * ((u + f₀ q₀ - 1) / α) :=
      mul_le_mul_of_nonpos_left ht2 (le_of_lt hα_neg)
    have h5 : α * ((u + f₀ q₀ - 1) / α) = u + f₀ q₀ - 1 := by
      field_simp [ne_of_lt hα_neg]
    linarith
  have hcontra : ∃ f : StrongDual ℝ E, (a : EReal) ≤ (f p : EReal) - Lstar f := by
    rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
    · rw [← hα0] at hlt
      have hδ : 0 < f₀ p + u := by linarith
      let δ : ℝ := f₀ p + u
      let t : ℝ := max 0 ((a - (g₀ p - c₀)) / δ)
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      have ht_ge : (a - (g₀ p - c₀)) / δ ≤ t := le_max_right _ _
      let f : StrongDual ℝ E := g₀ + t • f₀
      refine ⟨f, ?_⟩
      have hLstar_le : Lstar f ≤ ((c₀ - t * u : ℝ) : EReal) := by
        refine iSup_le fun q => ?_
        cases hLq : L q with
        | bot => exact absurd hLq (hbot q)
        | top => rw [EReal.sub_top]; exact bot_le
        | coe r =>
          have hq_in : (q, r) ∈ epi := by change L q ≤ (r : EReal); rw [hLq]
          have h3 := hgt (q, r) hq_in
          rw [hΦ, ← hα0] at h3
          have hgq := hg₀ q
          rw [hLq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hgq
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          simp only [f, add_apply, smul_apply, smul_eq_mul]
          have hf0q : f₀ q ≤ -u := by linarith
          have htf0 : t * f₀ q ≤ t * (-u) := mul_le_mul_of_nonneg_left hf0q ht_nonneg
          linarith
      have hstep : (a : EReal) ≤ (f p : EReal) - ((c₀ - t * u : ℝ) : EReal) := by
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        simp only [f, add_apply, smul_apply, smul_eq_mul]
        have htd : a - (g₀ p - c₀) ≤ t * δ := by
          have := mul_le_mul_of_nonneg_right ht_ge (le_of_lt hδ)
          rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
        change a - (g₀ p - c₀) ≤ t * (f₀ p + u) at htd
        linarith
      exact hstep.trans (EReal.sub_le_sub le_rfl hLstar_le)
    · let f : StrongDual ℝ E := α⁻¹ • f₀
      refine ⟨f, ?_⟩
      have hLstar_le : Lstar f ≤ ((-u / α : ℝ) : EReal) := by
        refine iSup_le fun q => ?_
        cases hLq : L q with
        | bot => exact absurd hLq (hbot q)
        | top => rw [EReal.sub_top]; exact bot_le
        | coe r =>
          have hq_in : (q, r) ∈ epi := by change L q ≤ (r : EReal); rw [hLq]
          have h3 := hgt (q, r) hq_in
          rw [hΦ] at h3
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          simp only [f, smul_apply, smul_eq_mul]
          have hαne : α ≠ 0 := ne_of_gt hα_pos
          have h4 : α * (α⁻¹ * f₀ q - r) < α * (-u / α) := by
            have hlhs : α * (α⁻¹ * f₀ q - r) = f₀ q - α * r := by field_simp [hαne]
            have hrhs : α * (-u / α) = -u := by field_simp [hαne]
            linarith
          exact le_of_lt (lt_of_mul_lt_mul_left h4 (le_of_lt hα_pos))
      have hstep : (a : EReal) ≤ (f p : EReal) - ((-u / α : ℝ) : EReal) := by
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        simp only [f, smul_apply, smul_eq_mul]
        have hαne : α ≠ 0 := ne_of_gt hα_pos
        have h4 : α * a < α * (α⁻¹ * f₀ p - -u / α) := by
          have hrhs : α * (α⁻¹ * f₀ p - -u / α) = f₀ p + u := by field_simp [hαne]; ring
          linarith
        exact le_of_lt (lt_of_mul_lt_mul_left h4 (le_of_lt hα_pos))
      exact hstep.trans (EReal.sub_le_sub le_rfl hLstar_le)
  obtain ⟨f, hf⟩ := hcontra
  have hle_sup : (a : EReal) ≤ ⨆ f : StrongDual ℝ E, (f p : EReal) - Lstar f :=
    hf.trans (le_iSup (fun f : StrongDual ℝ E => (f p : EReal) - Lstar f) f)
  exact not_le_of_gt ha_gt hle_sup

theorem OMA.solution : type_of% @OMA.S_mo_314024.main := by
  intro n X _ L hbot hlsc hconv p
  exact fenchel_moreau L hbot hlsc hconv p
