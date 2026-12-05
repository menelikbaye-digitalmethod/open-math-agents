import Mathlib

/-!
# A faithful transitive action of Thompson's group F without binary trees in its Schreier graph

Source: https://mathoverflow.net/questions/130216
Credit: @petepp2

Let `F = ⟨x₀, x₁ | [x₀x₁⁻¹, x₀⁻¹x₁x₀], [x₀x₁⁻¹, x₀⁻²x₁x₀²]⟩` be Thompson's group, with generating
set `{x₀^{±1}, x₁^{±1}}`. Is there a faithful transitive action of `F` on a set `X` whose Schreier
graph contains no binary tree? (The question is related to the amenability of `F`.)

The Schreier graph joins `x ≠ y` when `y = s • x` for a generator `s` or its inverse. A binary tree
in it is an injective graph homomorphism from the infinite rooted binary tree: vertices are finite
binary words, each word joined to its two one-letter extensions. We state the existence form.
-/

namespace OMA.S_mo_130216

/-- The generator `x₀`. -/
def a : FreeGroup (Fin 2) := FreeGroup.of 0
/-- The generator `x₁`. -/
def b : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The commutator `[x, y] = x y x⁻¹ y⁻¹`. -/
def comm (x y : FreeGroup (Fin 2)) : FreeGroup (Fin 2) := x * y * x⁻¹ * y⁻¹

/-- Thompson's group `F`. -/
abbrev ThompsonF := PresentedGroup
  ({comm (a * b⁻¹) (a⁻¹ * b * a), comm (a * b⁻¹) (a⁻¹ ^ 2 * b * a ^ 2)} : Set (FreeGroup (Fin 2)))

/-- The infinite rooted binary tree on binary words. -/
def binTree : SimpleGraph (List Bool) :=
  SimpleGraph.fromRel fun u v => ∃ c : Bool, v = u ++ [c]

/-- The Schreier graph of an action of `F` for the generators `x₀, x₁`. -/
def schreier (X : Type) [MulAction ThompsonF X] : SimpleGraph X :=
  SimpleGraph.fromRel fun x y => ∃ i : Fin 2, y = (PresentedGroup.of i : ThompsonF) • x

/-- MathOverflow 130216: `F` has a faithful transitive action whose Schreier graph contains no
binary tree. -/
theorem main : ∃ (X : Type) (_ : MulAction ThompsonF X),
    FaithfulSMul ThompsonF X ∧ MulAction.IsPretransitive ThompsonF X ∧
    ¬ ∃ f : binTree →g schreier X, Function.Injective f := by
  sorry

end OMA.S_mo_130216
