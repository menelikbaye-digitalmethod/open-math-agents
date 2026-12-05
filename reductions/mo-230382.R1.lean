import OMAStatements.S_mo_230382

namespace OMA.R_mo_230382_R1

open OMA.S_mo_230382

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ N r : ℕ, 5000 ≤ N → 1 ≤ r → r ≤ N → (((N - 1).choose r)) ∈ {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧ x = m₀.choose j * m₁.choose (r - j)}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ N r : ℕ, 5000 ≤ N → 1 ≤ r → r ≤ N → ∀ m ∈ {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧ x = m₀.choose j * m₁.choose (r - j)}, m ≤ (((N - 1).choose r))

theorem main : H1 → H2 → type_of% @OMA.S_mo_230382.main := by
  intro h1 h2 N r hN hr hrN
  exact ⟨h1 N r hN hr hrN, fun m hm => h2 N r hN hr hrN m hm⟩

end OMA.R_mo_230382_R1
