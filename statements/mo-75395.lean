import Mathlib

/-! Source: https://mathoverflow.net/questions/75395 -/

namespace OMA.S_mo_75395

/-- A lattice of rank n in Euclidean space has at most 2(2^n - 1)
shortest nonzero vectors. A basis over the integers specifies the rank.
The statement also covers lattices in a larger ambient dimension. -/
theorem main : ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (b : Module.Basis (Fin n) ℤ L),
    let S := {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖}
    Finite S ∧ Nat.card S ≤ 2 * (2 ^ n - 1) := by sorry

end OMA.S_mo_75395
