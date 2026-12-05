import OMAStatements.S_oeis_a214799

namespace OMA.R_oeis_a214799_R1

open OMA.S_oeis_a214799

/-- The proposed maximum belongs to a good `n`-element set for every `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (15 * 2 ^ (n - 3)) ∈
    {M : ℕ | ∃ S : Finset ℕ, S.card = n ∧ Good S ∧ M ∈ S ∧ ∀ x ∈ S, x ≤ M}

/-- Every maximum of a good `n`-element set is bounded below by the proposal. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ M ∈
    {M : ℕ | ∃ S : Finset ℕ, S.card = n ∧ Good S ∧ M ∈ S ∧ ∀ x ∈ S, x ≤ M},
    15 * 2 ^ (n - 3) ≤ M

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214799.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a214799_R1
