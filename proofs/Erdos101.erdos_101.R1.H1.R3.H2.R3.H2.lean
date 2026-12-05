import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3
-- Credit: @mht77

open EuclideanGeometry

/-- Bipartite averaging: if every `p ∈ W` has at least `c` `P`-neighbours in `S`, some `q ∈ S`
outside `Q` has at least `(c - |Q|) |W| / |S|` neighbours in `W` for the transposed relation. -/
theorem OMA_E101_R3H2_double_count {α : Type*} (S W Q : Finset α) (P P' : α → α → Prop)
    {dP : ∀ p, DecidablePred (P p)} {dP' : ∀ r, DecidablePred (P' r)}
    (hsym : ∀ p r, P p r → P' r p) (hW : W.Nonempty) (hWS : W ⊆ S)
    (hQ : ∀ w ∈ W, w ∉ Q) (c : ℝ)
    (hdeg : ∀ p ∈ W, c ≤ ((@Finset.filter α (P p) (dP p) S).card : ℝ)) :
    ∃ q ∈ S, q ∉ Q ∧
      (c - Q.card) * W.card ≤ ((@Finset.filter α (P' q) (dP' q) W).card : ℝ) * S.card := by
  classical
  let T : Finset α := S.filter (fun r => r ∉ Q)
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hWT : W ⊆ T := fun w hw => Finset.mem_filter.mpr ⟨hWS hw, hQ w hw⟩
  let f : α → ℕ := fun r => (@Finset.filter α (P' r) (dP' r) W).card
  obtain ⟨q, hqT, hqmax⟩ := Finset.exists_max_image T f (hW.mono hWT)
  refine ⟨q, hTS hqT, (Finset.mem_filter.mp hqT).2, ?_⟩
  have h1 : ∀ p ∈ W, (@Finset.filter α (P p) (dP p) S).card ≤
      (@Finset.filter α (P p) (dP p) T).card + Q.card := by
    intro p _
    have hsub : @Finset.filter α (P p) (dP p) S ⊆ @Finset.filter α (P p) (dP p) T ∪ Q := by
      intro r hr
      rw [Finset.mem_filter] at hr
      by_cases hrQ : r ∈ Q
      · exact Finset.mem_union_right _ hrQ
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr.1, hrQ⟩, hr.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ∑ p ∈ W, (@Finset.filter α (P p) (dP p) T).card ≤ ∑ r ∈ T, f r := by
    have e1 : ∀ p ∈ W, (@Finset.filter α (P p) (dP p) T).card =
        ∑ r ∈ T, @ite ℕ (P p r) (dP p r) 1 0 := fun p _ => Finset.card_filter _ _
    have e2 : ∀ r ∈ T, ∑ p ∈ W, @ite ℕ (P p r) (dP p r) 1 0 ≤ f r := by
      intro r _
      have e3 : ∑ p ∈ W, @ite ℕ (P p r) (dP p r) 1 0 =
          (@Finset.filter α (fun p => P p r) (fun p => dP p r) W).card :=
        (Finset.card_filter _ _).symm
      rw [e3]
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hsym p r hp.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    exact Finset.sum_le_sum e2
  have h3 : ∑ r ∈ T, f r ≤ S.card * f q := by
    calc ∑ r ∈ T, f r ≤ T.card • f q := Finset.sum_le_card_nsmul T f (f q) hqmax
      _ = T.card * f q := smul_eq_mul _ _
      _ ≤ S.card * f q := Nat.mul_le_mul_right _ (Finset.card_le_card hTS)
  have h4 : ∀ p ∈ W, c - Q.card ≤ (((@Finset.filter α (P p) (dP p) T).card : ℕ) : ℝ) := by
    intro p hp
    have := hdeg p hp
    have h1' : ((@Finset.filter α (P p) (dP p) S).card : ℝ) ≤
        ((@Finset.filter α (P p) (dP p) T).card : ℝ) + Q.card := by exact_mod_cast h1 p hp
    linarith
  have h5 : (W.card : ℝ) * (c - Q.card) ≤
      ∑ p ∈ W, (((@Finset.filter α (P p) (dP p) T).card : ℕ) : ℝ) := by
    have := Finset.card_nsmul_le_sum W _ (c - Q.card) h4
    rwa [nsmul_eq_mul] at this
  have h6 : (∑ p ∈ W, (((@Finset.filter α (P p) (dP p) T).card : ℕ) : ℝ)) ≤
      (S.card : ℝ) * (f q : ℝ) := by
    have := h2.trans h3
    exact_mod_cast this
  calc (c - Q.card) * W.card = (W.card : ℝ) * (c - Q.card) := mul_comm _ _
    _ ≤ (S.card : ℝ) * (f q : ℝ) := h5.trans h6
    _ = ((@Finset.filter α (P' q) (dP' q) W).card : ℝ) * S.card := mul_comm _ _

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H2 := by
  classical
  intro η hη S W hW hWS q1 q2 q3 h1 h2 h3 hdeg
  have hWne : W.Nonempty := Finset.card_pos.mp hW
  have hQ : ∀ w ∈ W, w ∉ ({q1, q2, q3} : Finset _) := by
    intro w hw hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact h1 hw
    · exact h2 hw
    · exact h3 hw
  obtain ⟨q, hqS, hqQ, hq⟩ := OMA_E101_R3H2_double_count S W {q1, q2, q3}
    (fun p r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set _))
    (fun r p => p ≠ r ∧ line[ℝ, r, p] ∈ linesWithPointsFor 4 (S : Set _))
    (dP' := fun _ _ => Classical.propDecidable _)
    (fun p r h => ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩)
    hWne hWS hQ (3 * η * (S.card : ℝ)) hdeg
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqQ
  refine ⟨q, hqS, hqQ.1, hqQ.2.1, hqQ.2.2, ?_⟩
  have hcard : ((({q1, q2, q3} : Finset _).card : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast Finset.card_le_three
  have hWnn : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have hle : (3 * η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤
      (3 * η * (S.card : ℝ) - (({q1, q2, q3} : Finset _).card : ℝ)) * (W.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hWnn
  refine hle.trans (hq.trans_eq ?_)
  congr!
