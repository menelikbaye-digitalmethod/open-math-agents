import OMAReductions.R_Erdos101_erdos_101_R13

-- Credit: @futurum-dev

/-! Maximize the number of retained four-point lines minus a fixed cost per
retained point. Removing a point deletes exactly its incident retained lines.
Each retained line is determined by two retained points, so density also bounds
the number of retained points. -/

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R13 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13.H1 := by
  classical
  intro δ hδ
  let η := min (δ / 2) 1
  have hη : 0 < η := lt_min (half_pos hδ) zero_lt_one
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  refine ⟨η, hη, 0, ?_⟩
  intro P Q _ _ hQ hdense
  let incident (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  let lines (S : Finset ℝ²) := Q.filter fun q => ∀ p ∈ P, incident p q → p ∈ S
  let cost := η * (P.card : ℝ)
  let score (S : Finset ℝ²) := ((lines S).card : ℝ) - cost * S.card
  obtain ⟨S, hS, hmax⟩ := exists_max_image P.powerset score
    ⟨P, mem_powerset.mpr (Subset.refl _)⟩
  have hSP := mem_powerset.mp hS
  let A := lines S
  have hsize : η * (P.card : ℝ) ^ 2 ≤ A.card := by
    have h := hmax P (mem_powerset.mpr (Subset.refl _))
    have hP : lines P = Q := filter_true_of_mem fun _ _ _ hp _ => hp
    change ((lines P).card : ℝ) - cost * P.card ≤ A.card - cost * S.card at h
    rw [hP] at h
    dsimp only [cost] at h
    have hnonneg : 0 ≤ cost * (S.card : ℝ) :=
      mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    dsimp only [cost] at hnonneg
    nlinarith only [hdense, h, hnonneg,
      mul_le_mul_of_nonneg_right hηδ (sq_nonneg (P.card : ℝ))]
  have h4 (q : ℝ²) (hq : q ∈ A) : (S.filter fun p => incident p q).card = 4 := by
    obtain ⟨hqQ, hqS⟩ := mem_filter.mp hq
    have he : S.filter (fun p => incident p q) = P.filter (fun p => incident p q) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun hp => ⟨hSP hp.1, hp.2⟩, fun hp => ⟨hqS p hp.1 hp.2, hp.2⟩⟩
    rw [he]
    exact hQ q hqQ
  have hpairs : A.card ≤ S.card ^ 2 := by
    have pair (q : ↥A) : ∃ p ∈ S.filter (fun p => incident p q.val),
        ∃ r ∈ S.filter (fun p => incident p q.val), p ≠ r :=
      one_lt_card.mp (by rw [h4 q.val q.property]; decide)
    choose p hp r hr hne using pair
    rw [← card_attach (s := A), pow_two, ← card_product]
    apply card_le_card_of_injOn (fun q => (p q, r q))
    · intro q _
      exact mem_product.mpr ⟨(mem_filter.mp (hp q)).1, (mem_filter.mp (hr q)).1⟩
    · intro q _ q' _ he
      have h1 := (mem_filter.mp (hp q')).2
      have h2 := (mem_filter.mp (hr q')).2
      have ep : p q = p q' := congrArg Prod.fst he
      have er : r q = r q' := congrArg Prod.snd he
      exact Subtype.ext (polar_unique_of_two_pts (hne q)
        (mem_filter.mp (hp q)).2 (mem_filter.mp (hr q)).2 (ep.symm ▸ h1) (er.symm ▸ h2))
  have hcard : (S.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hSP
  refine ⟨S, A, hSP, filter_subset _ _, ?_, ?_, h4, ?_⟩
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    have hpairR : (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hpairs
    have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_le_mul_of_nonneg_left hη1 hη.le]
    calc
      _ = η ^ 2 * (P.card : ℝ) ^ 2 := by ring
      _ ≤ η * (P.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hηsq (sq_nonneg _)
      _ ≤ _ := hsize.trans hpairR
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard 2) hη.le).trans hsize
  · intro p hp
    have hdrop : lines (S.erase p) = A.filter (fun q => ¬ incident p q) := by
      ext q
      simp only [A, lines, mem_filter, mem_erase]
      constructor
      · rintro ⟨hq, h⟩
        exact ⟨⟨hq, fun a ha hi => (h a ha hi).2⟩, fun hi => (h p (hSP hp) hi).1 rfl⟩
      · rintro ⟨⟨hq, h⟩, hn⟩
        exact ⟨hq, fun a ha hi => ⟨fun e => hn (e ▸ hi), h a ha hi⟩⟩
    have h := hmax (S.erase p) (mem_powerset.mpr ((erase_subset _ _).trans hSP))
    change ((lines (S.erase p)).card : ℝ) - cost * (S.erase p).card ≤ A.card - cost * S.card at h
    rw [hdrop] at h
    have hcount : ((S.erase p).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one hp
    have hcost := congrArg (cost * ·) hcount
    have hsplit : ((A.filter (fun q => incident p q)).card : ℝ) +
        ((A.filter (fun q => ¬ incident p q)).card : ℝ) = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A) (fun q => incident p q)
    calc
      η * (S.card : ℝ) ≤ cost := mul_le_mul_of_nonneg_left hcard hη.le
      _ ≤ ((A.filter fun q => incident p q).card : ℝ) := by nlinarith only [h, hcost, hsplit]
