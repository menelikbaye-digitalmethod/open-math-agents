import Mathlib

namespace OMA.S_mo_275803

/-!
MathOverflow 275803, "Linearly isometric Banach lattices"
(https://mathoverflow.net/questions/275803).

"Do there exist two Banach lattices which are linearly isometric but not Banach-lattice
isometric?"

A (real) Banach lattice is a real Banach space with a lattice order making it an ordered vector
space (`IsOrderedAddMonoid`, `PosSMulMono`) whose norm is solid (`HasSolidNorm`:
`|x| ≤ |y| → ‖x‖ ≤ ‖y‖`). A Banach-lattice isometry is a surjective linear isometry preserving
the lattice operations (equivalently `⊔`). `main` states the positive answer.
-/

theorem main :
    ∃ (E F : Type)
      (_ : NormedAddCommGroup E) (_ : Lattice E) (_ : IsOrderedAddMonoid E) (_ : HasSolidNorm E)
      (_ : NormedSpace ℝ E) (_ : PosSMulMono ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : Lattice F) (_ : IsOrderedAddMonoid F) (_ : HasSolidNorm F)
      (_ : NormedSpace ℝ F) (_ : PosSMulMono ℝ F) (_ : CompleteSpace F),
      Nonempty (E ≃ₗᵢ[ℝ] F) ∧ ¬ ∃ e : E ≃ₗᵢ[ℝ] F, ∀ x y : E, e (x ⊔ y) = e x ⊔ e y := by
  sorry

end OMA.S_mo_275803
