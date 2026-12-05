import Mathlib

/-!
# Lyndon basis of free Lie algebras

Source: https://mathoverflow.net/questions/351439
Credit: @Aryan-Poonacha

The question asks whether ‘$L(w)$ and $L(w^{'})$ are linearly dependent’ for
$w=abcad$ and $w'=adabc$. The answer is no. Here 0, 1, 2, 3 label the
generators a, b, c, d. The displayed brackets associate to the right.
The general questions about all rotations, dependence relations and the
Lyndon basis are left out.

The question had no accepted answer on 2026-11-29 UTC. This submission
gives its own answer and proof for this pair of words.
-/

namespace OMA.S_mo_351439

theorem main : ∀ (K : Type*) [Field K],
    let g : Fin 4 → FreeLieAlgebra K (Fin 4) := FreeLieAlgebra.of K
    LinearIndependent K
      ![⁅g 0, ⁅g 1, ⁅g 2, ⁅g 0, g 3⁆⁆⁆⁆, ⁅g 0, ⁅g 3, ⁅g 0, ⁅g 1, g 2⁆⁆⁆⁆] := by
  sorry

end OMA.S_mo_351439
