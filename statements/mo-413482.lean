import Mathlib

/-!
# Indices of rationally conjugate subgroups of Sp(4, ℤ)

Source: https://mathoverflow.net/questions/413482
Credit: @petepp2

Let `G₁, G₂ ≤ Sp(4, ℤ)` be conjugate by some `g ∈ GL(4, ℚ)`, i.e. `g G₁ g⁻¹ = G₂` inside `GL(4, ℚ)`.
Must `[Sp(4, ℤ) : G₁] = [Sp(4, ℤ) : G₂]`?

`Sp(4, ℤ)` is `Matrix.symplecticGroup (Fin 2) ℤ`, acting on `ℤ^{Fin 2 ⊕ Fin 2}`. `Subgroup.index`
is `0` for infinite index, so equality also covers "one index is finite iff the other is". We state
the positive answer.
-/

namespace OMA.S_mo_413482

/-- `Sp(4, ℤ)`. -/
abbrev Sp4 := Matrix.symplecticGroup (Fin 2) ℤ

/-- An integer matrix viewed over `ℚ`. -/
def toQ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  A.map (Int.cast)

/-- MathOverflow 413482: rationally conjugate subgroups of `Sp(4, ℤ)` have equal index. -/
theorem main : ∀ (G₁ G₂ : Subgroup Sp4) (g : GL (Fin 2 ⊕ Fin 2) ℚ),
    (∀ B : Sp4, B ∈ G₂ ↔ ∃ A ∈ G₁, toQ (B : Matrix _ _ ℤ) =
      (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix _ _ ℚ)) →
    G₁.index = G₂.index := by
  sorry

end OMA.S_mo_413482
