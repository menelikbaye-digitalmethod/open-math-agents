import OMAStatements.S_mo_508497

namespace OMA.R_mo_508497_R1

open OMA.S_mo_508497

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p q : ℕ, p.Prime → q.Prime → q < p → {n : ℕ | 1 ≤ n ∧ ord p q n p ≠ ord p q n q}.Infinite ∨ ∀ n : ℕ, 1 ≤ n → ord p q n p = ord p q n q)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p q : ℕ, p.Prime → q.Prime → q < p → {n : ℕ | 1 ≤ n ∧ ¬ n ∣ ord p q n p}.Infinite ∨ ∀ n : ℕ, 1 ≤ n → n ∣ ord p q n p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_508497.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_508497_R1
