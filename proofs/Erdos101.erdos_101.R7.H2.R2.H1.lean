import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R7
open scoped Classical

private lemma bad_lines_card (U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (F.filter fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      a * p 0 + b * p 1 = a * q 0 + b * q 1).card ≤ U.card := by
  let B := F.filter fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    a * p 0 + b * p 1 = a * q 0 + b * q 1
  let v : ℝ² := !₂[-b, a]
  have hdir L (hL : L ∈ B) : L.direction = ℝ ∙ v := by
    obtain ⟨hLF, p, _, q, _, hp, hq, hpq, hf⟩ := mem_filter.mp hL
    have hsp : ∃ c : ℝ, c ≠ 0 ∧ p -ᵥ q = c • v := by
      rcases hab with ha | hb
      · refine ⟨(p 1 - q 1) / a, div_ne_zero (fun h => hpq ?_) ha, ?_⟩
        · ext i; fin_cases i
          · have : a * (p 0 - q 0) = 0 := by linear_combination hf - b * h
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
          · exact sub_eq_zero.mp h
        · ext i; fin_cases i <;> simp [v] <;> field_simp [ha] <;> linarith
      · refine ⟨-(p 0 - q 0) / b, div_ne_zero (neg_ne_zero.mpr fun h => hpq ?_) hb, ?_⟩
        · ext i; fin_cases i
          · exact sub_eq_zero.mp h
          · have : b * (p 1 - q 1) = 0 := by linear_combination hf - a * h
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
        · ext i; fin_cases i <;> simp [v] <;> field_simp [hb] <;> linarith
    obtain ⟨c, hc, hv⟩ := hsp
    rw [← line_through (hF L hLF) hp hq hpq, direction_affineSpan, vectorSpan_pair, hv,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)]
  have ex L (hL : L ∈ B) : ∃ p ∈ U, p ∈ L := by
    obtain ⟨_, p, hp, _, _, hpL, _⟩ := mem_filter.mp hL; exact ⟨p, hp, hpL⟩
  let pt L := if hL : L ∈ B then (ex L hL).choose else 0
  have hpt L (hL : L ∈ B) : pt L ∈ U ∧ pt L ∈ L := by simpa only [pt, dif_pos hL] using (ex L hL).choose_spec
  exact card_le_card_of_injOn pt (fun L hL => (hpt L hL).1) fun L hL M hM h =>
    AffineSubspace.ext_of_direction_eq ((hdir L hL).trans (hdir M hM).symm)
      ⟨pt L, (hpt L hL).2, h ▸ (hpt M hM).2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2.H1 := by
  intro η hη
  refine ⟨η / 4, by positivity, ⌈8 / η⌉₊, ?_⟩
  intro U hsize _ hdense lam _ _
  have h8 : 8 ≤ η * (U.card : ℝ) := by
    have := (div_le_iff₀ hη).mp ((Nat.le_ceil (8 / η)).trans (by exact_mod_cast hsize : (⌈8 / η⌉₊ : ℝ) ≤ U.card))
    linarith
  have hU : 0 < (U.card : ℝ) := by nlinarith
  let F := (four_lines_finite U).toFinset
  have hF (L) (hL : L ∈ F) : L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    (four_lines_finite U).mem_toFinset.mp hL
  let D : Finset (ℝ × ℝ) := {(1, 0), (0, 1), (1, 1), (-lam, 1)}
  let bad (v : ℝ × ℝ) := F.filter fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    v.1 * p 0 + v.2 * p 1 = v.1 * q 0 + v.2 * q 1
  let good := F \ D.biUnion bad
  have hD : D.card ≤ 4 :=
    (card_insert_le ..).trans <| Nat.add_le_add_right ((card_insert_le ..).trans <|
      Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) 1) 1
  have hrem : (D.biUnion bad).card ≤ 4 * U.card :=
    card_biUnion_le.trans <| (sum_le_sum fun v hv => bad_lines_card U F hF (by simp [D] at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp)).trans <| by
      simpa using Nat.mul_le_mul_right U.card hD
  have hgood : (η / 2) * (U.card : ℝ) ^ 2 ≤ good.card := by
    have h1 : F.card ≤ good.card + (D.biUnion bad).card := by
      have := card_sdiff_add_card_inter F (D.biUnion bad)
      have := card_le_card (inter_subset_right (s₁ := F) (s₂ := D.biUnion bad))
      dsimp [good]; omega
    have hFcard : (F.card : ℝ) = ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card _ _).symm
    have h1R : (F.card : ℝ) ≤ good.card + (D.biUnion bad).card := by exact_mod_cast h1
    have hremR : ((D.biUnion bad).card : ℝ) ≤ 4 * U.card := by exact_mod_cast hrem
    nlinarith
  let act (W : Finset ℝ²) := good.filter fun L => U.filter (· ∈ L) ⊆ W
  let c := (η / 4) * (U.card : ℝ)
  obtain ⟨W, hW, hmax⟩ := exists_max_image U.powerset (fun W => ((act W).card : ℝ) - c * W.card)
    ⟨U, mem_powerset_self U⟩
  have hWU : W ⊆ U := mem_powerset.mp hW
  have hcardW : (W.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hWU
  have hactU : act U = good := by simp [act, filter_subset]
  have hscoreU := hmax U (mem_powerset_self U)
  rw [hactU] at hscoreU
  have hGbig : (η / 4) * (U.card : ℝ) ^ 2 ≤ (act W).card := by
    have : 0 ≤ c * W.card := by dsimp [c]; positivity
    dsimp [c] at hscoreU this; nlinarith
  have hG4 L (hL : L ∈ act W) : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
    obtain ⟨hLg, hsub⟩ := mem_filter.mp hL
    obtain ⟨⟨p, hp, q, hq, hpq, he⟩, hn⟩ := hF L (mem_sdiff.mp hLg).1
    refine ⟨⟨p, hsub (mem_filter.mpr ⟨hp, he ▸ left_mem_affineSpan_pair ℝ p q⟩),
      q, hsub (mem_filter.mpr ⟨hq, he ▸ right_mem_affineSpan_pair ℝ p q⟩), hpq, he⟩, ?_⟩
    rwa [show (L : Set ℝ²) ∩ W = (L : Set ℝ²) ∩ U from Set.ext fun r =>
      ⟨fun h => ⟨h.1, hWU h.2⟩, fun h => ⟨h.1, hsub (mem_filter.mpr ⟨h.2, h.1⟩)⟩⟩]
  have hGle : ((act W).card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
    have hsub : act W ⊆ (W ×ˢ W).image fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2] := fun L hL => by
      obtain ⟨p, hp, q, hq, _, he⟩ := (hG4 L hL).1
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, he⟩
    exact_mod_cast (card_le_card hsub).trans (card_image_le.trans (by simp [pow_two]))
  have hWbig : (η / 4) * (U.card : ℝ) ≤ W.card := by
    apply le_of_mul_le_mul_right _ hU
    nlinarith [mul_le_mul_of_nonneg_left hcardW (Nat.cast_nonneg W.card)]
  refine ⟨W, hWU, hWbig, fun p hp => ⟨(act W).filter (p ∈ ·), ?_,
    fun L hL => ⟨(mem_filter.mp hL).2, hG4 L (mem_filter.mp hL).1⟩⟩,
    act W, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardW 2) (by positivity)).trans hGbig,
    fun L hL => ⟨hG4 L hL, fun p hp q hq hpL hqL hpq => ?_⟩⟩
  · let W' := W.erase p
    have hscore' := hmax W' (mem_powerset.mpr ((erase_subset p W).trans hWU))
    have hactSub : act W' ⊆ act W := fun L hL =>
      mem_filter.mpr ⟨(mem_filter.mp hL).1, (mem_filter.mp hL).2.trans (erase_subset p W)⟩
    have hdiff : act W \ act W' ⊆ (act W).filter (p ∈ ·) := fun L hL => by
      obtain ⟨hLW, hLW'⟩ := mem_sdiff.mp hL
      refine mem_filter.mpr ⟨hLW, by_contra fun hpL => hLW' <| mem_filter.mpr ⟨(mem_filter.mp hLW).1,
        fun q hq => mem_erase.mpr ⟨fun he => hpL (he ▸ (mem_filter.mp hq).2), (mem_filter.mp hLW).2 hq⟩⟩⟩
    have hle : ((act W).card : ℝ) ≤ (act W').card + ((act W).filter (p ∈ ·)).card := by
      have := card_le_card hdiff
      rw [card_sdiff_of_subset hactSub] at this
      have := card_le_card hactSub
      exact_mod_cast (by omega : (act W).card ≤ (act W').card + ((act W).filter (p ∈ ·)).card)
    have hW' : (W'.card : ℝ) + 1 = W.card := by exact_mod_cast card_erase_add_one hp
    have : c ≤ ((act W).filter (p ∈ ·)).card := by nlinarith
    exact (mul_le_mul_of_nonneg_left hcardW (by positivity)).trans this
  · obtain ⟨hLF, hnot⟩ := mem_sdiff.mp (mem_filter.mp hL).1
    have proj v (hv : v ∈ D) : v.1 * p 0 + v.2 * p 1 ≠ v.1 * q 0 + v.2 * q 1 := fun eq =>
      hnot (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hLF, p, hWU hp, q, hWU hq, hpL, hqL, hpq, eq⟩⟩)
    exact ⟨by simpa using proj (1, 0) (by simp [D]),
      by simpa using proj (0, 1) (by simp [D]),
      by simpa using proj (1, 1) (by simp [D]),
      by simpa [sub_eq_add_neg, add_comm] using proj (-lam, 1) (by simp [D])⟩
