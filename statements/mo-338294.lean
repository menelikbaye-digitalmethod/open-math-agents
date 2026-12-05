import Mathlib

/-!
# Finite subquotients of Thompson's group F

Source: https://mathoverflow.net/questions/338294
Credit: @petepp2

Is every finite subquotient (quotient of a subgroup) of R. Thompson's group `F` soluble? Finite
quotients of `F` itself are abelian; the poser expects a positive answer.

We use the standard two-generator presentation
`F = ⟨A, B | [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩` (Cannon–Floyd–Parry). We state the positive answer.
-/

namespace OMA.S_mo_338294

/-- The generator `A`. -/
def A : FreeGroup (Fin 2) := FreeGroup.of 0
/-- The generator `B`. -/
def B : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The commutator `[x, y] = x y x⁻¹ y⁻¹`. -/
def comm (x y : FreeGroup (Fin 2)) : FreeGroup (Fin 2) := x * y * x⁻¹ * y⁻¹

/-- Thompson's group `F`. -/
abbrev ThompsonF := PresentedGroup
  ({comm (A * B⁻¹) (A⁻¹ * B * A), comm (A * B⁻¹) (A⁻¹ ^ 2 * B * A ^ 2)} : Set (FreeGroup (Fin 2)))

/-- MathOverflow 338294: every finite subquotient of `F` is soluble. -/
theorem main : ∀ (H : Subgroup ThompsonF) (N : Subgroup H) [N.Normal],
    Finite (H ⧸ N) → Group.IsSolvable (H ⧸ N) := by
  sorry

end OMA.S_mo_338294
