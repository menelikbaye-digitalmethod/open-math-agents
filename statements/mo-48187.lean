import Mathlib

/-!
# A commutative ring where `SL₃(R)` and `SL₂(R)` have the same finite subgroups

Source: https://mathoverflow.net/questions/48187
Credit: @petepp2

Does there exist a commutative ring `R` such that `SL₃(R)` and `SL₂(R)` have the same finite
subgroups (up to isomorphism)?

We state the positive answer, for a nonzero ring `R` (for the zero ring both groups are trivial):
a finite group embeds into `SL₃(R)` if and only if it embeds into `SL₂(R)`.
-/

namespace OMA.S_mo_48187

/-- MathOverflow 48187: some nonzero commutative ring `R` has `SL₃(R)` and `SL₂(R)` with the same
finite subgroups up to isomorphism. -/
theorem main : ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧
    ∀ (F : Type) [Group F] [Finite F],
      (∃ f : F →* Matrix.SpecialLinearGroup (Fin 3) R, Function.Injective f) ↔
        (∃ f : F →* Matrix.SpecialLinearGroup (Fin 2) R, Function.Injective f) := by
  sorry

end OMA.S_mo_48187
