import OMAStatements.S_oeis_a096021

namespace OMA.R_oeis_a096021_R1

open OMA.S_oeis_a096021

/-- The proposed extremal value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → (vals.getD (n - 1) 0) ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = n}

/-- Every element of the defining set has the proposed extremal value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ∀ m ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = n}, m ≤ (vals.getD (n - 1) 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096021.main := by
  intro h1 h2 n hn hn2
  exact ⟨h1 n hn hn2, fun m hm => h2 n hn hn2 m hm⟩

end OMA.R_oeis_a096021_R1
