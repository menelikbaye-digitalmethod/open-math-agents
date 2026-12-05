import OMAStatements.S_oeis_a332710

namespace OMA.R_oeis_a332710_R1

open OMA.S_oeis_a332710

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (b n) ∈ {v : ℤ | ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ v = (T n k : ℤ)}

/-- Every element of the defining set is bounded below by the proposed least value. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m ∈ {v : ℤ | ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ v = (T n k : ℤ)}, (b n) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332710.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a332710_R1
