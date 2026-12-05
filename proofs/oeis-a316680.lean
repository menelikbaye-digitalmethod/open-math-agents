import OMAStatements.S_oeis_a316680

open OMA.S_oeis_a316680

private def cycle : Finset ℕ := {1376, 8016, 5346, 2970, 1650}

private theorem cycle_properties {n : ℕ} (hm : n ∈ cycle) :
    step n ∈ cycle ∧ step n ≠ n ∧ n ≤ 8016 := by
  simp only [cycle, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem orbit_mem_cycle (k : ℕ) : orbit 1376 k ∈ cycle := by
  induction k with
  | zero => decide
  | succ k ih => exact (cycle_properties ih).1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316680.main) := by
  intro conjecture
  rcases conjecture 1376 (by decide) with ⟨k, hk⟩ | grows
  · exact (cycle_properties (orbit_mem_cycle k)).2.1 hk
  · obtain ⟨K, hK⟩ := grows 8016
    exact (Nat.not_lt_of_ge (cycle_properties (orbit_mem_cycle K)).2.2)
      (hK K (Nat.le_refl K))
