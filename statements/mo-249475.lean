import Mathlib
open scoped Matrix

namespace OMA.S_mo_249475

/-- The parity sign matters already for two odd elements of the standard
`1|1` supermatrix algebra: their graded commutator is the anticommutator
`AB+BA=I`, while the ordinary commutator is `diag(1,−1)`. This concrete
calculation illustrates MathOverflow 249475; tensor-product superalgebra
brackets and the full Yang–Baxter equation are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;1,0]
    A*B+B*A = 1 ∧ A*B-B*A = !![1,0;0,-1] ∧ A*B+B*A ≠ A*B-B*A := by
  sorry

end OMA.S_mo_249475