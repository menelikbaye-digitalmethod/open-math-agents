import OMAStatements.S_oeis_a167675

namespace OMA.R_oeis_a167675_R1

open OMA.S_oeis_a167675

/-- The proposed extremal value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → a n ≠ 0 → (a n) ∈ {m : ℕ | 1 ≤ m ∧ {k : ℕ | Orderly m k}.ncard = n - 1}

/-- Every element of the defining set has the proposed extremal value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → a n ≠ 0 → ∀ m ∈ {m : ℕ | 1 ≤ m ∧ {k : ℕ | Orderly m k}.ncard = n - 1}, (a n) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167675.main := by
  intro h1 h2 n hn hn2
  exact ⟨h1 n hn hn2, fun m hm => h2 n hn hn2 m hm⟩

end OMA.R_oeis_a167675_R1
