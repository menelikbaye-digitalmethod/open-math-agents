import Mathlib

/-! Source: https://mathoverflow.net/questions/282979 -/

namespace OMA.S_mo_282979

open scoped BigOperators

/-- A real linear combination of the rows of a binary matrix. -/
def rowCombo {m n : ℕ} (A : Fin m → Fin n → Bool) (c : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, c i * (if A i j then 1 else 0)

/-- A linear feasibility test yielding a nonnegative row combination for each attainable support. -/
theorem main : ∀ {m n : ℕ} (A : Fin m → Fin n → Bool) (S : Finset (Fin n)),
    (∃ c : Fin m → ℝ, (∀ j, 0 ≤ rowCombo A c j) ∧
      ∀ j, (rowCombo A c j ≠ 0 ↔ j ∈ S)) ↔
    ∃ c : Fin m → ℝ, (∀ j ∈ S, 1 ≤ rowCombo A c j) ∧
      ∀ j ∉ S, rowCombo A c j = 0 := by sorry

end OMA.S_mo_282979
