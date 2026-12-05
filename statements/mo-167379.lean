import Mathlib

/-! Source: https://mathoverflow.net/questions/167379 -/

open Matrix

namespace OMA.S_mo_167379

/-- A bipartite edge pattern is reachable by elementary row operations on the
given matrix exactly when its rows can be chosen with the indicated
supports to span the original row space. An invertible left multiplier
represents a sequence of elementary row operations. -/
theorem main : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (edge : Fin m → Fin n → Prop),
    (∃ P : Matrix (Fin m) (Fin m) ℝ, IsUnit P ∧
      ∀ i j, edge i j ↔ (P * M) i j ≠ 0) ↔
    (∃ rows : Fin m → Fin n → ℝ,
      (∀ i j, edge i j ↔ rows i j ≠ 0) ∧
      Submodule.span ℝ (Set.range rows) = Submodule.span ℝ (Set.range M.row)) := by sorry

end OMA.S_mo_167379
