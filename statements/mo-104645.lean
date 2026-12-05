import Mathlib

/-!
# Unique positive definite root of a noncommutative matrix polynomial

Source: https://mathoverflow.net/questions/104645
Credit: @MBMMurad

For symmetric positive definite matrices `C_0, …, C_{n-1}`, the asker considers
`G(X) = X^n - ∑_{i=0}^{n-1} (C_i X^i + X^i C_i)` and asks: "Does there exist a unique symmetric
positive definite solution to G(X) = 0?" We state the affirmative answer.

Conventions: real `d × d` matrices with `d ≥ 1` and degree `n ≥ 1` (for `n = 0`, `G(X) = 1` has no
root); `Matrix.PosDef` over `ℝ` includes symmetry. The `C_i` need not commute (the question's edit
treats commuting `C_i` only as a special case).
-/

namespace OMA.S_mo_104645

/-- `G(X) = X^n - ∑_{i<n} (C_i X^i + X^i C_i)`, keeping both multiplication orders. -/
def G {R : Type*} [Ring R] {d n : ℕ} (C : Fin n → Matrix (Fin d) (Fin d) R)
    (X : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  X ^ n - ∑ i : Fin n, (C i * X ^ i.val + X ^ i.val * C i)

theorem main : ∀ d n : ℕ, 0 < d → 0 < n →
    ∀ C : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (C i).PosDef) →
      ∃! X : Matrix (Fin d) (Fin d) ℝ, X.PosDef ∧ G C X = 0 := by
  sorry

end OMA.S_mo_104645
