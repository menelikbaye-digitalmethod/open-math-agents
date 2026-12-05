import OMAStatements.S_oeis_a229492

open OMA.S_oeis_a229492

private theorem sameReps {N : ℕ} (he : N % 2 = 0) (h4 : N ≠ 4) :
    reps true N = reps false N := by
  ext p
  simp only [reps, Finset.mem_filter, Finset.mem_range, Bool.false_eq_true,
    false_implies, true_implies, and_true]
  constructor
  · rintro ⟨hr, hle, hp, hq, _⟩
    exact ⟨hr, hle, hp, hq⟩
  · rintro ⟨hr, hle, hp, hq⟩
    refine ⟨hr, hle, hp, hq, ?_⟩
    rcases hp.eq_two_or_odd with h | h <;> rcases hq.eq_two_or_odd with h' | h' <;> omega

private theorem allReps (N : ℕ) : (reps false N).Nonempty ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = N := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hr, _, h1, h2, _⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp hr
    exact ⟨p, N-p, h1, h2, by omega⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    rcases le_total p q with h | h
    · exact ⟨p, by simp [reps, hp, hq, h]⟩
    · exact ⟨q, by simp [reps, hp, hq, h]⟩

private theorem away {N n : ℕ} (h4 : N ≠ 4) :
    N ∈ fiber true n ↔ N ∈ fiber false n := by
  by_cases he : N % 2 = 0
  · simp [fiber, he, sameReps he h4]
  · simp [fiber, he]

theorem OMA.solution : type_of% @OMA.S_oeis_a229492.main := by
  have ht2 : 2 ∈ fiber true 0 := by simp only [fiber, Set.mem_setOf_eq]; decide
  have ht4 : 4 ∈ fiber true 0 := by simp only [fiber, Set.mem_setOf_eq]; decide
  have hf4 : 4 ∈ fiber false 1 := by simp only [fiber, Set.mem_setOf_eq]; decide
  have hn0 : 4 ∉ fiber false 0 := by simp only [fiber, Set.mem_setOf_eq]; decide
  have hn1 : 4 ∉ fiber true 1 := by simp only [fiber, Set.mem_setOf_eq]; decide
  have hpair : ({2, 4} : Set ℕ) ⊆ fiber true 0 := by
    intro N hN
    rcases Set.mem_insert_iff.mp hN with rfl | hN
    · exact ht2
    · exact (Set.mem_singleton_iff.mp hN) ▸ ht4
  have hcard : ({2, 4} : Set ℕ).encard = 2 := Set.encard_pair (by decide)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro hg
    have heq : fiber true 0 = {2,4} := by
      apply Set.Subset.antisymm _ hpair
      rintro N ⟨hpos, he, hc⟩
      by_cases h2 : N = 2
      · simp [h2]
      by_cases h4 : N = 4
      · simp [h4]
      have hne := (allReps N).mpr (hg N (by omega) he)
      rw [sameReps he h4] at hc
      exact False.elim ((Finset.card_pos.mpr hne).ne' hc)
    rwa [heq]
  · intro hc N hN he
    by_cases h4 : N = 4
    · exact ⟨2, 2, by decide, by decide, by omega⟩
    apply (allReps N).mp
    by_contra hempty
    have hz : (reps false N).card = 0 := by
      by_contra! h
      exact hempty (Finset.card_pos.mp (by omega))
    have hmem : N ∈ fiber true 0 := (away h4).mpr ⟨by omega, he, hz⟩
    have heq := (Set.toFinite ({2,4} : Set ℕ)).eq_of_subset_of_encard_le hpair
      (hc.trans hcard.symm).le
    rw [← heq] at hmem
    simp at hmem
    omega
  · have heq : fiber true 0 = insert 4 (fiber false 0) := by
      ext N
      by_cases h : N = 4
      · subst N
        simp [ht4]
      · simpa [h] using (away (n := 0) h)
    rw [heq, Set.encard_insert_of_notMem hn0]
  · have heq : fiber false 1 = insert 4 (fiber true 1) := by
      ext N
      by_cases h : N = 4
      · subst N
        simp [hf4]
      · simpa [h] using (away (n := 1) h).symm
    rw [heq, Set.encard_insert_of_notMem hn1]
  · intro n hn
    congr 1
    ext N
    by_cases h : N = 4
    · subst N
      have ht : (reps true 4).card = 0 := by decide
      have hf : (reps false 4).card = 1 := by decide
      simp [fiber, ht, hf] <;> omega
    · exact away h
