import OMAStatements.S_oeis_a109326

namespace OMA.R_oeis_a109326_R1

open OMA.S_oeis_a109326

/-- The proposed integer is positive and has exactly `n` palindromic representations. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    ((∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82) ∈
      {m : ℕ | 0 < m ∧ numPal m = n}

/-- Every positive integer with exactly `n` palindromic representations is bounded below by the proposal. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∀ m ∈ {m : ℕ | 0 < m ∧ numPal m = n},
    (∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82 ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109326.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a109326_R1
