import Mathlib

/-! # Is an operadic monoidal functor a relative right Kan extension?
https://mathoverflow.net/questions/477116

We test the assertion on the identity strong symmetric monoidal functor of the one-object strict symmetric monoidal category with endomorphisms Z/2, both composition and tensor being addition. In its category of operators over finite pointed sets an arrow over `u` has one label per output. Composition adds the outer label to the sum of the inner labels over that output. Thus the following is the extension-of-transformations test (with competitor the identity itself) required by the relative right Kan universal property. -/
namespace OMA.S_mo_477116

abbrev Label := ZMod 2

/-- Naturality of a transformation on the unary fiber. -/
def UnaryNatural (a : Label) : Prop := ∀ b : Label, a + b = b + a

/-- Naturality over the base of a vertical endotransformation of the identity
on the category of operators, in arity coordinates. `none` means basepoint. -/
def OverNatural (t : (n : ℕ) → Fin n → Label) : Prop :=
  ∀ (n m : ℕ) (u : Fin n → Option (Fin m)) (b : Fin m → Label) (j : Fin m),
    b j + (∑ i : Fin n, if u i = some j then t n i else 0) = t m j + b j

theorem main : ∀ a : Label, UnaryNatural a →
    ∃ t : (n : ℕ) → Fin n → Label, OverNatural t ∧ t 1 0 = a := by sorry

end OMA.S_mo_477116
