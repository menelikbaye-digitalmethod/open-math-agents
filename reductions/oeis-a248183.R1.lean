import OMAStatements.S_oeis_a248183

namespace OMA.R_oeis_a248183_R1

open OMA.S_oeis_a248183

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (proposal n) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℚ)^2}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℚ)^2}, (proposal n) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248183.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a248183_R1
