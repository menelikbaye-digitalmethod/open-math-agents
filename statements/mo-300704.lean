import Mathlib

/-!
# Fixed points of the swapped inversion

Source: https://mathoverflow.net/questions/300704

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For any additive group, the map (x,y) ↦ (-y,-x) is an involution whose
fixed points are exactly the anti-diagonal pairs (x,-x). Applied to the
elliptic-curve group law, this identifies the fixed locus of the
involution in the question. The quotient surface and its equations are
not constructed here.
-/
namespace OMA.S_mo_300704

theorem main : ∀ {A : Type*} [AddGroup A] (x y : A),
    ((-y, -x) = (x, y) ↔ y = -x) ∧
    (-(-x), -(-y)) = (x, y) ∧
    Function.Injective (fun z : A => (z, -z)) := by
  sorry
end OMA.S_mo_300704