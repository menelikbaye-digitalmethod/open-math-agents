import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
-- Credit: @Oceanswave
/-! Minimizing `A.card` among subsets `A ⊆ T` with potential `|A| - (η / 6) * n * (|π₁(A)| + |π₂(A)| + |π₃(A)|) ≥ (η / 2) * n ^ 2` yields a dense core with all three coordinate degrees at least `(η / 6) * n`. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H3 := by
  classical
  intro η hη n S hSn T hT
  let π1 : ↥S × ↥S × ↥S → ↥S := fun u => u.1
  let π2 : ↥S × ↥S × ↥S → ↥S := fun u => u.2.1
  let π3 : ↥S × ↥S × ↥S → ↥S := fun u => u.2.2
  let imgSum : Finset (↥S × ↥S × ↥S) → ℕ := fun A =>
    (A.image π1).card + (A.image π2).card + (A.image π3).card
  let Φ : Finset (↥S × ↥S × ↥S) → ℝ := fun A =>
    (A.card : ℝ) - (η / 6) * (n : ℝ) * (imgSum A : ℝ)
  have himg_le : ∀ (f : ↥S × ↥S × ↥S → ↥S) (A : Finset (↥S × ↥S × ↥S)),
      (A.image f).card ≤ n := by
    intro f A
    have h1 : (A.image f).card ≤ (Finset.univ : Finset ↥S).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_coe] at h1
    exact h1.trans hSn
  have hΦT : (η / 2) * (n : ℝ) ^ 2 ≤ Φ T := by
    have hsum_le : imgSum T ≤ 3 * n := by
      have h1 := himg_le π1 T
      have h2 := himg_le π2 T
      have h3 := himg_le π3 T
      dsimp only [imgSum]
      omega
    have hsumR : (imgSum T : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hsum_le
    have hmul : (η / 6) * (n : ℝ) * (imgSum T : ℝ) ≤ (η / 6) * (n : ℝ) * (3 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsumR (by positivity)
    dsimp only [Φ]
    linarith
  let C : Finset (Finset (↥S × ↥S × ↥S)) :=
    T.powerset.filter (fun A => (η / 2) * (n : ℝ) ^ 2 ≤ Φ A)
  have hTC : T ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl T), hΦT⟩
  obtain ⟨T', hT'C, hT'min⟩ := Finset.exists_min_image C Finset.card ⟨T, hTC⟩
  have hT'sub : T' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hT'C).1
  have hΦT' : (η / 2) * (n : ℝ) ^ 2 ≤ Φ T' := (Finset.mem_filter.mp hT'C).2
  have hT'card : (η / 2) * (n : ℝ) ^ 2 ≤ (T'.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (η / 6) * (n : ℝ) * (imgSum T' : ℝ) := by positivity
    dsimp only [Φ] at hΦT'
    linarith
  have hstep : ∀ (t : ↥S × ↥S × ↥S), t ∈ T' → ∀ (f : ↥S × ↥S × ↥S → ↥S),
      (f = π1 ∨ f = π2 ∨ f = π3) →
      (η / 6) * (n : ℝ) ≤ ((T'.filter (fun u => f u = f t)).card : ℝ) := by
    intro t ht f hf
    by_contra hlt
    have hdeg : ((T'.filter (fun u => f u = f t)).card : ℝ) < (η / 6) * (n : ℝ) :=
      lt_of_not_ge hlt
    let A' : Finset (↥S × ↥S × ↥S) := T'.filter (fun u => f u ≠ f t)
    have hA'sub : A' ⊆ T' := Finset.filter_subset _ _
    have ht_not : t ∉ A' := fun h => (Finset.mem_filter.mp h).2 rfl
    have hA'lt : A'.card < T'.card :=
      Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hA'sub, fun hEq => ht_not (by rw [hEq]; exact ht)⟩)
    have hpart : (T'.filter (fun u => f u = f t)).card + A'.card = T'.card :=
      Finset.card_filter_add_card_filter_not (s := T') (fun u => f u = f t)
    have hpartR : ((T'.filter (fun u => f u = f t)).card : ℝ) + (A'.card : ℝ) = (T'.card : ℝ) := by
      exact_mod_cast hpart
    have hmono : ∀ g : ↥S × ↥S × ↥S → ↥S, (A'.image g).card ≤ (T'.image g).card := fun g =>
      Finset.card_le_card (Finset.image_subset_image hA'sub)
    have hstrict : (A'.image f).card + 1 ≤ (T'.image f).card := by
      have hsub_er : A'.image f ⊆ (T'.image f).erase (f t) := by
        intro y hy
        obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hy
        have hu := Finset.mem_filter.mp huA
        exact Finset.mem_erase.mpr ⟨hu.2, Finset.mem_image_of_mem f hu.1⟩
      have hmem : f t ∈ T'.image f := Finset.mem_image_of_mem f ht
      have hpos : 0 < (T'.image f).card := Finset.card_pos.mpr ⟨f t, hmem⟩
      have hle : (A'.image f).card ≤ (T'.image f).card - 1 := by
        rw [← Finset.card_erase_of_mem hmem]
        exact Finset.card_le_card hsub_er
      omega
    have himg_drop : imgSum A' + 1 ≤ imgSum T' := by
      have h1 := hmono π1
      have h2 := hmono π2
      have h3 := hmono π3
      dsimp only [imgSum]
      rcases hf with rfl | rfl | rfl <;> omega
    have himg_dropR : (imgSum A' : ℝ) + 1 ≤ (imgSum T' : ℝ) := by exact_mod_cast himg_drop
    have hmul_drop : (η / 6) * (n : ℝ) * ((imgSum A' : ℝ) + 1) ≤
        (η / 6) * (n : ℝ) * (imgSum T' : ℝ) :=
      mul_le_mul_of_nonneg_left himg_dropR (by positivity)
    have hΦA' : (η / 2) * (n : ℝ) ^ 2 ≤ Φ A' := by
      dsimp only [Φ] at hΦT' ⊢
      linarith
    have hA'C : A' ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hA'sub.trans hT'sub), hΦA'⟩
    have hle_min : T'.card ≤ A'.card := hT'min A' hA'C
    omega
  exact ⟨T', hT'sub, hT'card, fun t ht =>
    ⟨hstep t ht π1 (Or.inl rfl), hstep t ht π2 (Or.inr (Or.inl rfl)),
      hstep t ht π3 (Or.inr (Or.inr rfl))⟩⟩
