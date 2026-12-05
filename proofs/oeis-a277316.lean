import OMAStatements.S_oeis_a277316

open OMA.S_oeis_a277316

theorem OMA.solution : type_of% @OMA.S_oeis_a277316.main := by
  classical
  intro hu
  have h (i : ℕ) : goodIndex (Nat.nth Nat.Prime i) :=
    hu _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)
  constructor
  · intro i
    exact ⟨_, h i, rfl⟩
  · refine ⟨fun i => Nat.count goodIndex (Nat.nth Nat.Prime i), ?_, ?_⟩
    · intro i j hij
      exact Nat.count_strict_mono (h i) (Nat.nth_strictMono Nat.infinite_setOfPred_prime hij)
    · intro i
      simp only [primeTerms, irredTerms, Nat.nth_count (h i)]
