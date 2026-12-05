import OMAStatements.S_oeis_a380450

namespace OMA.R_oeis_a380450_R1

open OMA.S_oeis_a380450

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → {m : ℕ | 1 ≤ m ∧ a m = a n}.Infinite)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ v : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = v)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380450.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380450_R1
