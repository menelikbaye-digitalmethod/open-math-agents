import OMAStatements.S_oeis_a316678

open OMA.S_oeis_a316678 (orbit step)

private def C : Finset ℕ := {1376, 8016, 5346, 2970, 1650}

private theorem F : ∀ x ∈ C, step x ∈ C ∧ step x ≠ x ∧ x ≤ 8016 := by decide

private theorem O (k : ℕ) : orbit 1376 k ∈ C := by
  induction k with
  | zero => decide
  | succ k ih => exact (F _ ih).1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316678.main) := by
  intro h
  rcases h 1376 (by decide) with ⟨k, hk⟩ | hgrow
  · exact (F _ (O k)).2.1 hk
  · obtain ⟨N, hN⟩ := hgrow 8016
    exact (not_lt_of_ge (F _ (O N)).2.2) (hN N le_rfl)
