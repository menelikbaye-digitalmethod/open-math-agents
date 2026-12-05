import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2

open EuclideanGeometry

theorem OMAln_line (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (p : ℝ²) (hp : p ∈ L) :
    ∃ r, r ∈ V ∧ r ≠ p ∧ L = line[ℝ, p, r] := by
  obtain ⟨⟨p', hp', q', hq', hne, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ {p, p', q'} := collinear_insert_of_mem_affineSpan_pair hp
  have h1 : line[ℝ, p', q'] = affineSpan ℝ {p, p', q'} :=
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hne
  by_cases h : p' = p
  · refine ⟨q', hq', fun h' => hne (h.trans h'.symm), ?_⟩
    rw [h1]
    exact (hcol.affineSpan_eq_of_ne (by simp) (by simp) (fun h' => hne (h.trans h'))).symm
  · refine ⟨p', hp', h, ?_⟩
    rw [h1]
    exact (hcol.affineSpan_eq_of_ne (by simp) (by simp) (fun h' => h h'.symm)).symm

open scoped Classical in
theorem OMAln_fiber (V : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (m : AffineSubspace ℝ ℝ² → ℝ²) (hm : ∀ L ∈ B, m L ∈ V ∧ m L ∈ L) (p : ℝ²) :
    (B.filter (fun L => m L = p)).card ≤ V.card := by
  have hex : ∀ L ∈ B.filter (fun L => m L = p), ∃ r, r ∈ V ∧ r ≠ p ∧ L = line[ℝ, p, r] := by
    intro L hL
    obtain ⟨hLB, hmL⟩ := Finset.mem_filter.1 hL
    exact OMAln_line V L (hB L hLB) p (hmL ▸ (hm L hLB).2)
  apply Finset.card_le_card_of_injOn
    (fun L => if h : ∃ r, r ∈ V ∧ r ≠ p ∧ L = line[ℝ, p, r] then h.choose else p)
  · intro L hL
    have h := hex L hL
    simp only [dif_pos h]
    exact h.choose_spec.1
  · intro L1 hL1 L2 hL2 heq
    have h1 := hex L1 hL1
    have h2 := hex L2 hL2
    simp only [dif_pos h1, dif_pos h2] at heq
    rw [h1.choose_spec.2.2, h2.choose_spec.2.2, heq]

open scoped Classical in
theorem OMAln_main (δ : ℝ) (hδ : 0 < δ) : ∃ a : ℝ, 0 < a ∧ ∀ V S : Finset ℝ²,
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ B.card →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∀ m : AffineSubspace ℝ ℝ² → ℝ², (∀ L ∈ B, m L ∈ V ∧ m L ∈ L) →
    a * (V.card : ℝ) ^ 2 ≤ (B.filter (fun L => m L ∈ S)).card ∨
    ∃ T ⊆ V, Disjoint T S ∧ a * (V.card : ℝ) ≤ T.card ∧
      ∀ p ∈ T, a * (V.card : ℝ) ≤ (B.filter (fun L => m L = p)).card := by
  refine ⟨δ / 3, by positivity, ?_⟩
  intro V S B hBcard hB m hm
  by_cases hfirst : δ / 3 * (V.card : ℝ) ^ 2 ≤ (B.filter (fun L => m L ∈ S)).card
  · exact Or.inl hfirst
  right
  rw [not_le] at hfirst
  have hn : (0 : ℝ) < (V.card : ℝ) := by
    rcases Nat.eq_zero_or_pos V.card with h0 | h0
    · rw [h0] at hfirst
      have h1 : (0 : ℝ) ≤ ((B.filter (fun L => m L ∈ S)).card : ℝ) := by positivity
      norm_num at hfirst
      linarith
    · exact_mod_cast h0
  refine ⟨V.filter (fun p => p ∉ S ∧
      δ / 3 * (V.card : ℝ) ≤ ((B.filter (fun L => m L = p)).card : ℝ)),
    Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hp hpS
    exact (Finset.mem_filter.1 hp).2.1 hpS
  · have hsplit : (B.filter (fun L => m L ∈ S)).card + (B.filter (fun L => ¬ m L ∈ S)).card
        = B.card := Finset.card_filter_add_card_filter_not _
    have hmaps : ((B.filter (fun L => ¬ m L ∈ S) : Finset _) : Set _).MapsTo m
        (V.filter (fun p => p ∉ S) : Finset ℝ²) := by
      intro L hL
      have hL' := Finset.mem_filter.1 (Finset.mem_coe.1 hL)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hm L hL'.1).1, hL'.2⟩)
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    have hterm : ∀ p ∈ V.filter (fun p => p ∉ S),
        (((B.filter (fun L => ¬ m L ∈ S)).filter (fun L => m L = p)).card : ℝ) ≤
          (if p ∈ V.filter (fun p => p ∉ S ∧
            δ / 3 * (V.card : ℝ) ≤ ((B.filter (fun L => m L = p)).card : ℝ))
            then (V.card : ℝ) else 0) + δ / 3 * (V.card : ℝ) := by
      intro p hp
      have hle : (((B.filter (fun L => ¬ m L ∈ S)).filter (fun L => m L = p)).card : ℝ) ≤
          ((B.filter (fun L => m L = p)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hpV := Finset.mem_filter.1 hp
      split_ifs with hT
      · have : ((B.filter (fun L => m L = p)).card : ℝ) ≤ (V.card : ℝ) := by
          exact_mod_cast OMAln_fiber V B hB m hm p
        have h3 : (0 : ℝ) ≤ δ / 3 * (V.card : ℝ) := by positivity
        linarith
      · have hlt : ((B.filter (fun L => m L = p)).card : ℝ) < δ / 3 * (V.card : ℝ) := by
          by_contra hcon
          exact hT (Finset.mem_filter.2 ⟨hpV.1, hpV.2, not_lt.1 hcon⟩)
        linarith
    have hsum : (((B.filter (fun L => ¬ m L ∈ S)).card : ℕ) : ℝ) ≤
        ((V.filter (fun p => p ∉ S ∧
          δ / 3 * (V.card : ℝ) ≤ ((B.filter (fun L => m L = p)).card : ℝ))).card : ℝ) *
            (V.card : ℝ) + (V.card : ℝ) * (δ / 3 * (V.card : ℝ)) := by
      rw [hfib, Nat.cast_sum]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have hc1 : (((V.filter (fun p => p ∉ S)).filter (fun p => p ∈ V.filter (fun p => p ∉ S ∧
          δ / 3 * (V.card : ℝ) ≤ ((B.filter (fun L => m L = p)).card : ℝ)))).card : ℝ) ≤
          ((V.filter (fun p => p ∉ S ∧
          δ / 3 * (V.card : ℝ) ≤ ((B.filter (fun L => m L = p)).card : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.1 hp).2)
      have hc2 : (((V.filter (fun p => p ∉ S)).card : ℕ) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h3 : (0 : ℝ) ≤ δ / 3 * (V.card : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hc1 hn.le, mul_le_mul_of_nonneg_right hc2 h3]
    have hBR : ((B.card : ℕ) : ℝ) = ((B.filter (fun L => m L ∈ S)).card : ℝ) +
        ((B.filter (fun L => ¬ m L ∈ S)).card : ℝ) := by
      exact_mod_cast hsplit.symm
    have hkey : δ / 3 * (V.card : ℝ) * (V.card : ℝ) <
        ((V.filter (fun p => p ∉ S ∧
          δ / 3 * (V.card : ℝ) ≤ ((B.filter (fun L => m L = p)).card : ℝ))).card : ℝ) *
            (V.card : ℝ) := by
      nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_right hkey hn.le)
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2.H1 := by
  intro δ hδ
  exact OMAln_main δ hδ
