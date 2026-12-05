import OMAStatements.S_oeis_a399793

namespace OMA.R_oeis_a399793_R1

open OMA.S_oeis_a399793

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → (if n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then n / 2 else n / 2 - 1) ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ Bad s ∧ s.card = k}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ m ∈ {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ Bad s ∧ s.card = k}, m ≤ (if n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then n / 2 else n / 2 - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399793.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a399793_R1
