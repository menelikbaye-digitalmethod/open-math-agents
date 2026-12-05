import OMAStatements.S_oeis_a183761

-- Problem: A183761, rows-increasing nonsingular matrices are as many as positive-determinant ones.
-- Credit: @bnb9001

namespace L0

open OMA.S_oeis_a183761

lemma L1 (M : (ℕ × ℕ) × (ℕ × ℕ)) : det M.swap = - det M := by
  unfold det; simp; ring

lemma L2 {n : ℕ} {M : (ℕ × ℕ) × (ℕ × ℕ)} (h : M ∈ mats n) : M.swap ∈ mats n := by
  unfold mats at *
  simp only [Finset.mem_product] at *
  exact ⟨h.2, h.1⟩

lemma L3 (n : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ) → Prop) [DecidablePred p] :
    ((mats n).filter p).card = ((mats n).filter (fun M => p M.swap)).card := by
  refine Finset.card_bij (fun M _ => M.swap) ?_ ?_ ?_
  · intro M hM
    simp only [Finset.mem_filter] at hM ⊢
    exact ⟨L2 hM.1, by simpa using hM.2⟩
  · intro M _ M' _ h
    exact Prod.swap_injective h
  · intro M hM
    simp only [Finset.mem_filter] at hM
    exact ⟨M.swap, by simp only [Finset.mem_filter]; exact ⟨L2 hM.1, hM.2⟩, by simp⟩

end L0

open L0 OMA.S_oeis_a183761 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183761.main := by
  intro n _
  set N := (mats n).filter (fun M => det M ≠ 0) with hN
  -- split by row order
  have h1 : ((mats n).filter (fun M => RowLt M.1 M.2 ∧ det M ≠ 0)).card +
      ((mats n).filter (fun M => RowLt M.2 M.1 ∧ det M ≠ 0)).card = N.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext M
      simp only [hN, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> tauto
      · rintro ⟨hm, hd⟩
        obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := M
        have : a ≠ c ∨ b ≠ d := by
          by_contra! h
          obtain ⟨rfl, rfl⟩ := h
          exact hd (by unfold det; ring)
        refine (?_ : _ ∨ _).imp (⟨hm, ·, hd⟩) (⟨hm, ·, hd⟩)
        simp only [RowLt]
        omega
    · rw [Finset.disjoint_filter]
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨h, _⟩ ⟨h', _⟩
      simp only [RowLt] at h h'
      omega
  have h2 : ((mats n).filter (fun M => RowLt M.1 M.2 ∧ det M ≠ 0)).card =
      ((mats n).filter (fun M => RowLt M.2 M.1 ∧ det M ≠ 0)).card := by
    rw [L3 n]
    congr 1
    ext M
    simp [L1]
  -- split by sign of the determinant
  have h3 : ((mats n).filter (fun M => 0 < det M)).card +
      ((mats n).filter (fun M => det M < 0)).card = N.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext M
      simp only [hN, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
      · rintro ⟨hm, hd⟩
        exact (lt_or_gt_of_ne hd).symm.imp (⟨hm, ·⟩) (⟨hm, ·⟩)
    · rw [Finset.disjoint_filter]
      intro M _ h h'
      omega
  have h4 : ((mats n).filter (fun M => 0 < det M)).card =
      ((mats n).filter (fun M => det M < 0)).card := by
    rw [L3 n]
    congr 1
    ext M
    simp [L1]
  omega
