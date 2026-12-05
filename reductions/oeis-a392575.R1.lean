import OMAStatements.S_oeis_a392575

namespace OMA.R_oeis_a392575_R1

open OMA.S_oeis_a392575

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ n : ℕ, m < n ∧ ∃ k : ℕ, (lucas (3 * n) + 2 ^ k).Prime)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Set.Infinite {n : ℕ | ¬ (lucas n + 1).Prime ∧
      ∃ k : ℕ, 0 < k ∧ (lucas n + 2 ^ k).Prime})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392575.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a392575_R1
