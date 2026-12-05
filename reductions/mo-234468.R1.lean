import OMAStatements.S_mo_234468

namespace OMA.R_mo_234468_R1

open OMA.S_mo_234468

/-- The `i = 0` least admissible index is `2`. -/
def H1 : Prop := IsLeast {n : ℕ | admissible 0 n} 2

/-- The `i = 1` least admissible index is `3`. -/
def H2 : Prop := IsLeast {n : ℕ | admissible 1 n} 3

/-- For `i ≥ 2`, candidates exist and agree exactly with the admissible indices. -/
def H3 : Prop :=
  ∀ i : ℕ, 2 ≤ i →
    (∃ n : ℕ, IsLeast {m : ℕ | candidate i m} n) ∧
    (∀ n : ℕ, IsLeast {m : ℕ | admissible i m} n ↔ IsLeast {m : ℕ | candidate i m} n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_234468.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_234468_R1
