import OMAStatements.S_oeis_a215343

namespace OMA.R_oeis_a215343_R1

open OMA.S_oeis_a215343

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Set.Infinite {m : ℕ | Poulet m ∧ ∃ n p : ℕ, 1 ≤ n ∧ Poulet p ∧ m = (n + 1) * p ^ 2 - n * p}

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ p : ℕ, Poulet p → Set.Infinite {m : ℕ | Poulet m ∧ ∃ n : ℕ, 1 ≤ n ∧ m = (n + 1) * p ^ 2 - n * p}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215343.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a215343_R1
