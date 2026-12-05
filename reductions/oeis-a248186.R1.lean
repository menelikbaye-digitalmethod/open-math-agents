import OMAStatements.S_oeis_a248186

namespace OMA.R_oeis_a248186_R1

open OMA.S_oeis_a248186

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → (⌊threshold n - 1⌋₊) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℝ)^3}, (⌊threshold n - 1⌋₊) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248186.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a248186_R1
