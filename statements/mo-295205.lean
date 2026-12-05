import Mathlib
/-! # Low-rank solution of generalized Sylvester equation
https://mathoverflow.net/questions/295205

A sufficient pencil condition is a common generalized eigenvalue for the right pencil (A,C) and the left pencil (D,B), in that order. The nonzero low-rank solution is distinct from the always available zero solution.
-/
namespace OMA.S_mo_295205
theorem main : ∀ {K : Type} [Field K] {n : ℕ}, 0 < n →
  ∀ A B C D : Matrix (Fin n) (Fin n) K,
  A.det ≠ 0 → B.det ≠ 0 → C.det ≠ 0 → D.det ≠ 0 →
  (∃ (t : K) (u v : Fin n → K), u ≠ 0 ∧ v ≠ 0 ∧
    A.mulVec u = t • C.mulVec u ∧ Matrix.vecMul v D = t • Matrix.vecMul v B) →
  ∃ X : Matrix (Fin n) (Fin n) K, X ≠ 0 ∧ X.rank ≤ 1 ∧ A * X * B - C * X * D = 0 := by sorry
end OMA.S_mo_295205
