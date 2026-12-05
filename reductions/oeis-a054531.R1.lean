import OMAStatements.S_oeis_a054531

namespace OMA.R_oeis_a054531_R1

open OMA.S_oeis_a054531

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ((n / Nat.gcd n k)) ∈ {p : ℕ | 0 < p ∧ ∃ μ : Nat.Partition (n * (n - 1) / 2 + k), step^[p] μ.parts = μ.parts}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ m ∈ {p : ℕ | 0 < p ∧ ∃ μ : Nat.Partition (n * (n - 1) / 2 + k), step^[p] μ.parts = μ.parts}, ((n / Nat.gcd n k)) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054531.main := by
  intro h1 h2 n k hk hkn
  exact ⟨h1 n k hk hkn, fun m hm => h2 n k hk hkn m hm⟩

end OMA.R_oeis_a054531_R1
