import OMAStatements.S_oeis_a190646

open OMA.S_oeis_a190646 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a190646.main) := fun H => by
  have h : IsLeast {k : ℕ | 1 ≤ k ∧ d (k - 1) = 6 ∧ d (k + 1) = 6} 19 := by
    refine ⟨by decide, fun k hk => ?_⟩
    by_contra! e
    exact (by decide +kernel : ∀ j < 19, ¬ (1 ≤ j ∧ d (j - 1) = 6 ∧ d (j + 1) = 6)) k e hk
  exact (by decide : ¬ Even 19) (H 3 (by decide) (by decide) 19 h)
