import OMAStatements.S_mo_348211

namespace OMA.R_mo_348211_R1

open OMA.S_mo_348211

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime q p → ((Nat.clog 2 p + 2)) ∈ {c : ℕ | ∃ A : Finset ℤ, Mediated p A ∧ (q : ℤ) ∈ A ∧ A.card = c}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime q p → ∀ m ∈ {c : ℕ | ∃ A : Finset ℤ, Mediated p A ∧ (q : ℤ) ∈ A ∧ A.card = c}, ((Nat.clog 2 p + 2)) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_mo_348211.main := by
  intro h1 h2 p q hq hqp hcop
  exact ⟨h1 p q hq hqp hcop, fun m hm => h2 p q hq hqp hcop m hm⟩

end OMA.R_mo_348211_R1
