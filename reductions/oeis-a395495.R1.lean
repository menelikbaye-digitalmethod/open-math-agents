import OMAStatements.S_oeis_a395495

namespace OMA.R_oeis_a395495_R1

open OMA.S_oeis_a395495

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (if n ≤ 3 then 2 * n - 1 else n * (n - 1) / 2 + 3) ∈ {k : ℕ | ∃ container : Finset Cell, Universal n container ∧ container.card = k}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {k : ℕ | ∃ container : Finset Cell, Universal n container ∧ container.card = k}, (if n ≤ 3 then 2 * n - 1 else n * (n - 1) / 2 + 3) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395495.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a395495_R1
