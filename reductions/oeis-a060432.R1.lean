import OMAStatements.S_oeis_a060432

namespace OMA.R_oeis_a060432_R1

open OMA.S_oeis_a060432

/-- The proposed least admissible diameter is attained for every positive `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n) ∈ {D : ℕ | ∃ S : Finset ℤ, S.card = n + 1 ∧ admissible S ∧ diameter S = D}

/-- Every admissible diameter is bounded below by the proposed least diameter. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ D ∈ {D : ℕ | ∃ S : Finset ℤ, S.card = n + 1 ∧ admissible S ∧ diameter S = D}, a n ≤ D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060432.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a060432_R1
