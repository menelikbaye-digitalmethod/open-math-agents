import OMAReductions.R_Erdos101_erdos_101_R33

/-!
# Barycentric simplex basis and normalized Menelaus line duality (`Erdos101.erdos_101.R33.H1`)

Given a five-free finite point set `S ⊆ ℝ²` with `5 ≤ S.card` and a family `B` of four-point lines,
we extract three non-collinear points `v₀, v₁, v₂ ∈ S`, construct the unique barycentric coordinate
functions `w₀, w₁, w₂ : ℝ² → ℝ`, and assign each vertex-avoiding line `L ∈ B_trans` its nonzero
normalized Menelaus coefficients `β L, γ L` with `p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0`.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33.H1 := by
  classical
  intro S B hS5 hnc hB
  obtain ⟨v₀, hv₀S, v₁, hv₁S, hne01⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hex_v₂ : ∃ v₂ ∈ S, v₂ ∉ line[ℝ, v₀, v₁] := by
    by_contra hcol
    push Not at hcol
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hS5
    have hnotcol : ¬ Collinear ℝ (A : Set ℝ²) :=
      hnc (A : Set ℝ²) (Finset.coe_subset.mpr hAS) A.finite_toSet
        ((Set.ncard_coe_finset A).trans hAcard)
    apply hnotcol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v₀, v₁ -ᵥ v₀, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hcol p (hAS hp))
    exact ⟨r, by simpa [AffineMap.lineMap_apply] using hr.symm⟩
  obtain ⟨v₂, hv₂S, hv₂_not⟩ := hex_v₂
  have hne02 : v₀ ≠ v₂ := fun h => hv₂_not (h ▸ left_mem_affineSpan_pair ℝ v₀ v₁)
  have hne12 : v₁ ≠ v₂ := fun h => hv₂_not (h ▸ right_mem_affineSpan_pair ℝ v₀ v₁)
  have hpt_eq : ∀ p q : ℝ², p 0 = q 0 → p 1 = q 1 → p = q := by
    intro p q h0 h1
    ext i
    fin_cases i <;> assumption
  have hline_iff : ∀ a b p : ℝ², p ∈ line[ℝ, a, b] ↔
      ∃ t : ℝ, (1 - t) * a 0 + t * b 0 = p 0 ∧ (1 - t) * a 1 + t * b 1 = p 1 := by
    intro a b p
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_, ?_⟩
      · have := congrArg (fun x : ℝ² => x 0) ht
        simpa [AffineMap.lineMap_apply_module] using this
      · have := congrArg (fun x : ℝ² => x 1) ht
        simpa [AffineMap.lineMap_apply_module] using this
    · rintro ⟨t, h0, h1⟩
      refine ⟨t, hpt_eq _ _ ?_ ?_⟩
      · simpa [AffineMap.lineMap_apply_module] using h0
      · simpa [AffineMap.lineMap_apply_module] using h1
  let Δ : ℝ := (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)
  have hΔ : Δ ≠ 0 := by
    intro hΔ0
    apply hv₂_not
    rw [hline_iff]
    by_cases h0 : v₁ 0 - v₀ 0 ≠ 0
    · refine ⟨(v₂ 0 - v₀ 0) / (v₁ 0 - v₀ 0), ?_, ?_⟩
      · field_simp [h0]
        ring
      · dsimp [Δ] at hΔ0
        field_simp [h0]
        linarith
    · push Not at h0
      have h1 : v₁ 1 - v₀ 1 ≠ 0 := by
        intro h10
        apply hne01
        exact hpt_eq v₀ v₁ (by linarith) (by linarith)
      refine ⟨(v₂ 1 - v₀ 1) / (v₁ 1 - v₀ 1), ?_, ?_⟩
      · dsimp [Δ] at hΔ0
        field_simp [h1]
        linarith
      · field_simp [h1]
        ring
  let w₁ : ℝ² → ℝ := fun p => ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ
  let w₂ : ℝ² → ℝ := fun p => ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ
  let w₀ : ℝ² → ℝ := fun p => 1 - w₁ p - w₂ p
  have hbary : ∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
      w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
      w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1 := by
    intro p
    refine ⟨by dsimp [w₀]; ring, ?_, ?_⟩
    · dsimp [w₀, w₁, w₂]
      field_simp [hΔ]
      dsimp [Δ]
      ring
    · dsimp [w₀, w₁, w₂]
      field_simp [hΔ]
      dsimp [Δ]
      ring
  have hw₀v₀ : w₀ v₀ = 1 := by dsimp [w₀, w₁, w₂]; field_simp [hΔ]; dsimp [Δ]; ring
  have hw₁v₀ : w₁ v₀ = 0 := by dsimp [w₁]; ring
  have hw₂v₀ : w₂ v₀ = 0 := by dsimp [w₂]; ring
  have hw₀v₁ : w₀ v₁ = 0 := by dsimp [w₀, w₁, w₂]; field_simp [hΔ]; dsimp [Δ]; ring
  have hw₁v₁ : w₁ v₁ = 1 := by exact div_self hΔ
  have hw₂v₁ : w₂ v₁ = 0 := by dsimp [w₂]; ring
  have hw₀v₂ : w₀ v₂ = 0 := by dsimp [w₀, w₁, w₂]; field_simp [hΔ]; dsimp [Δ]; ring
  have hw₁v₂ : w₁ v₂ = 0 := by dsimp [w₁]; ring
  have hw₂v₂ : w₂ v₂ = 1 := by exact div_self hΔ
  have hw_aff : ∀ a b p : ℝ², ∀ t : ℝ,
      (1 - t) * a 0 + t * b 0 = p 0 → (1 - t) * a 1 + t * b 1 = p 1 →
      w₀ p = (1 - t) * w₀ a + t * w₀ b ∧
      w₁ p = (1 - t) * w₁ a + t * w₁ b ∧
      w₂ p = (1 - t) * w₂ a + t * w₂ b := by
    intro a b p t h0 h1
    dsimp [w₀, w₁, w₂]
    rw [← h0, ← h1]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hΔ]; dsimp [Δ]; ring
    · field_simp [hΔ]; ring
    · field_simp [hΔ]; ring
  let B_trans : Finset (AffineSubspace ℝ ℝ²) :=
    B.filter (fun L => v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L)
  let hasPair : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∃ a b : ℝ², a ≠ b ∧ line[ℝ, a, b] = L
  let aL : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : hasPair L then h.choose else 0
  let bL : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : hasPair L then h.choose_spec.choose else 0
  let c₀ : AffineSubspace ℝ ℝ² → ℝ := fun L => w₁ (aL L) * w₂ (bL L) - w₂ (aL L) * w₁ (bL L)
  let c₁ : AffineSubspace ℝ ℝ² → ℝ := fun L => w₂ (aL L) * w₀ (bL L) - w₀ (aL L) * w₂ (bL L)
  let c₂ : AffineSubspace ℝ ℝ² → ℝ := fun L => w₀ (aL L) * w₁ (bL L) - w₁ (aL L) * w₀ (bL L)
  let β : AffineSubspace ℝ ℝ² → ℝ := fun L => c₁ L / c₀ L
  let γ : AffineSubspace ℝ ℝ² → ℝ := fun L => c₂ L / c₀ L
  refine ⟨v₀, v₁, v₂, w₀, w₁, w₂, B_trans, β, γ,
    hv₀S, hv₁S, hv₂S, hne01, hne02, hne12, hbary,
    hw₀v₀, hw₁v₀, hw₂v₀, hw₀v₁, hw₁v₁, hw₂v₁, hw₀v₂, hw₁v₂, hw₂v₂, rfl, ?_⟩
  intro L hL
  obtain ⟨hLB, hv₀L, hv₁L, hv₂L⟩ := Finset.mem_filter.mp hL
  have hpairL : hasPair L := by
    obtain ⟨⟨a, _, b, _, hab, he⟩, _⟩ := hB L hLB
    exact ⟨a, b, hab, he⟩
  have haLbL_ne : aL L ≠ bL L := by
    dsimp [aL, bL]
    rw [dif_pos hpairL, dif_pos hpairL]
    exact hpairL.choose_spec.choose_spec.1
  have hL_span : line[ℝ, aL L, bL L] = L := by
    dsimp [aL, bL]
    rw [dif_pos hpairL, dif_pos hpairL]
    exact hpairL.choose_spec.choose_spec.2
  let a := aL L
  let b := bL L
  have hdet_id : ∀ p : ℝ²,
      c₀ L * w₀ p + c₁ L * w₁ p + c₂ L * w₂ p =
        (w₁ b - w₁ a) * (w₂ p - w₂ a) - (w₂ b - w₂ a) * (w₁ p - w₁ a) := by
    intro p
    dsimp [c₀, c₁, c₂, a, b, w₀]
    ring
  have heq_det : ∀ p : ℝ², p ∈ L ↔ c₀ L * w₀ p + c₁ L * w₁ p + c₂ L * w₂ p = 0 := by
    intro p
    constructor
    · intro hp
      rw [← hL_span, hline_iff] at hp
      obtain ⟨t, ht0, ht1⟩ := hp
      obtain ⟨hw0, hw1, hw2⟩ := hw_aff a b p t ht0 ht1
      rw [hw0, hw1, hw2]
      dsimp [c₀, c₁, c₂, a, b]
      ring
    · intro hp0
      rw [hdet_id p] at hp0
      rw [← hL_span, hline_iff]
      by_cases h1 : w₁ b - w₁ a ≠ 0
      · let t : ℝ := (w₁ p - w₁ a) / (w₁ b - w₁ a)
        have hwt1 : (1 - t) * w₁ a + t * w₁ b = w₁ p := by
          dsimp [t]; field_simp [h1]; ring
        have hwt2 : (1 - t) * w₂ a + t * w₂ b = w₂ p := by
          dsimp [t]; field_simp [h1]; linarith
        have hwt0 : (1 - t) * w₀ a + t * w₀ b = w₀ p := by
          have ha_sum := (hbary a).1
          have hb_sum := (hbary b).1
          have hp_sum := (hbary p).1
          linear_combination ((1 - t) * ha_sum + t * hb_sum - hp_sum) - hwt1 - hwt2
        refine ⟨t, ?_, ?_⟩
        · rw [← (hbary a).2.1, ← (hbary b).2.1, ← (hbary p).2.1]
          calc
            (1 - t) * (w₀ a * v₀ 0 + w₁ a * v₁ 0 + w₂ a * v₂ 0) +
                t * (w₀ b * v₀ 0 + w₁ b * v₁ 0 + w₂ b * v₂ 0)
                = ((1 - t) * w₀ a + t * w₀ b) * v₀ 0 + ((1 - t) * w₁ a + t * w₁ b) * v₁ 0 +
                    ((1 - t) * w₂ a + t * w₂ b) * v₂ 0 := by ring
            _ = w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 := by rw [hwt0, hwt1, hwt2]
        · rw [← (hbary a).2.2, ← (hbary b).2.2, ← (hbary p).2.2]
          calc
            (1 - t) * (w₀ a * v₀ 1 + w₁ a * v₁ 1 + w₂ a * v₂ 1) +
                t * (w₀ b * v₀ 1 + w₁ b * v₁ 1 + w₂ b * v₂ 1)
                = ((1 - t) * w₀ a + t * w₀ b) * v₀ 1 + ((1 - t) * w₁ a + t * w₁ b) * v₁ 1 +
                    ((1 - t) * w₂ a + t * w₂ b) * v₂ 1 := by ring
            _ = w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 := by rw [hwt0, hwt1, hwt2]
      · push Not at h1
        have h2 : w₂ b - w₂ a ≠ 0 := by
          intro h20
          apply haLbL_ne
          have hw1eq : w₁ a = w₁ b := by linarith
          have hw2eq : w₂ a = w₂ b := by linarith
          have hw0eq : w₀ a = w₀ b := by
            have ha_sum := (hbary a).1
            have hb_sum := (hbary b).1
            linarith
          apply hpt_eq
          · have ha0 := (hbary a).2.1
            have hb0 := (hbary b).2.1
            rw [← ha0, ← hb0, hw0eq, hw1eq, hw2eq]
          · have ha1 := (hbary a).2.2
            have hb1 := (hbary b).2.2
            rw [← ha1, ← hb1, hw0eq, hw1eq, hw2eq]
        let t : ℝ := (w₂ p - w₂ a) / (w₂ b - w₂ a)
        have hwt2 : (1 - t) * w₂ a + t * w₂ b = w₂ p := by
          dsimp [t]; field_simp [h2]; ring
        have hwt1 : (1 - t) * w₁ a + t * w₁ b = w₁ p := by
          have hw1eq : w₁ b = w₁ a := by linarith
          rw [hw1eq] at hp0 ⊢
          rw [sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hp0
          rcases hp0 with hzero | h1p
          · exact False.elim (h2 hzero)
          · linarith
        have hwt0 : (1 - t) * w₀ a + t * w₀ b = w₀ p := by
          have ha_sum := (hbary a).1
          have hb_sum := (hbary b).1
          have hp_sum := (hbary p).1
          linear_combination ((1 - t) * ha_sum + t * hb_sum - hp_sum) - hwt1 - hwt2
        refine ⟨t, ?_, ?_⟩
        · rw [← (hbary a).2.1, ← (hbary b).2.1, ← (hbary p).2.1]
          calc
            (1 - t) * (w₀ a * v₀ 0 + w₁ a * v₁ 0 + w₂ a * v₂ 0) +
                t * (w₀ b * v₀ 0 + w₁ b * v₁ 0 + w₂ b * v₂ 0)
                = ((1 - t) * w₀ a + t * w₀ b) * v₀ 0 + ((1 - t) * w₁ a + t * w₁ b) * v₁ 0 +
                    ((1 - t) * w₂ a + t * w₂ b) * v₂ 0 := by ring
            _ = w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 := by rw [hwt0, hwt1, hwt2]
        · rw [← (hbary a).2.2, ← (hbary b).2.2, ← (hbary p).2.2]
          calc
            (1 - t) * (w₀ a * v₀ 1 + w₁ a * v₁ 1 + w₂ a * v₂ 1) +
                t * (w₀ b * v₀ 1 + w₁ b * v₁ 1 + w₂ b * v₂ 1)
                = ((1 - t) * w₀ a + t * w₀ b) * v₀ 1 + ((1 - t) * w₁ a + t * w₁ b) * v₁ 1 +
                    ((1 - t) * w₂ a + t * w₂ b) * v₂ 1 := by ring
            _ = w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 := by rw [hwt0, hwt1, hwt2]
  have hc₀ : c₀ L ≠ 0 := by
    intro h0
    apply hv₀L
    rw [heq_det v₀, hw₀v₀, hw₁v₀, hw₂v₀, h0]
    ring
  have hc₁ : c₁ L ≠ 0 := by
    intro h1
    apply hv₁L
    rw [heq_det v₁, hw₀v₁, hw₁v₁, hw₂v₁, h1]
    ring
  have hc₂ : c₂ L ≠ 0 := by
    intro h2
    apply hv₂L
    rw [heq_det v₂, hw₀v₂, hw₁v₂, hw₂v₂, h2]
    ring
  have hratio : ∀ r0 r1 r2 x0 x1 x2 : ℝ, r0 ≠ 0 →
      (r0 * x0 + r1 * x1 + r2 * x2 = 0 ↔ x0 + (r1 / r0) * x1 + (r2 / r0) * x2 = 0) := by
    intro r0 r1 r2 x0 x1 x2 hr0
    constructor
    · intro h
      have h1 : x0 + (r1 / r0) * x1 + (r2 / r0) * x2 = (r0 * x0 + r1 * x1 + r2 * x2) / r0 := by
        field_simp [hr0]
      rw [h1, h, zero_div]
    · intro h
      have h1 : r0 * x0 + r1 * x1 + r2 * x2 = r0 * (x0 + (r1 / r0) * x1 + (r2 / r0) * x2) := by
        field_simp [hr0]
      rw [h1, h, mul_zero]
  refine ⟨div_ne_zero hc₁ hc₀, div_ne_zero hc₂ hc₀, fun p => ?_⟩
  exact (heq_det p).trans (hratio (c₀ L) (c₁ L) (c₂ L) (w₀ p) (w₁ p) (w₂ p) hc₀)
