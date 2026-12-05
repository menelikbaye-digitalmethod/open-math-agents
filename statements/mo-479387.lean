import Mathlib

/-! # Descent of classifying stack
https://mathoverflow.net/questions/479387

We give the finite étale groupoid presentation in Galois sets (geometric
points with conjugation). The atlas is the two sheets of Spec ℂ; arrows
are those of the action of constant C₄ through parity on the sheets.
Thus the associated quotient stack is [Spec ℂ / C₄]. We verify the
geometric fiber is connected with constant band C₂ and that the atlas
object has no effective conjugation datum, even up to isomorphism.
-/
namespace OMA.S_mo_479387
abbrev Sheet := ZMod 2
abbrev Deck := ZMod 4
def parity : Deck →+* Sheet := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
/-- Geometric arrows of the quotient presentation. -/
def Arrow (x y : Sheet) := {a : Deck // parity a + x = y}
def ident (x : Sheet) : Arrow x x := ⟨0, by simp⟩
def comp {x y z : Sheet} (a : Arrow x y) (b : Arrow y z) : Arrow x z :=
  ⟨b.val + a.val, by rw [map_add, add_assoc, a.property, b.property]⟩
/-- Conjugation swaps the two sheets and fixes the constant deck labels. -/
def conjArrow {x y : Sheet} (a : Arrow x y) : Arrow (x+1) (y+1) :=
  ⟨a.val, by rw [← add_assoc, a.property]⟩
/-- A real descent datum on a geometric object, with the cocycle equation
expressed on arrow labels (the double conjugate sheet is the original). -/
def RealDatum (x : Sheet) := {a : Arrow x (x+1) // (comp a (conjArrow a)).val = (ident x).val}

theorem main :
    (∀ x y : Sheet, Nonempty (Arrow x y)) ∧
    (∃ band : (x : Sheet) → Sheet ≃ Arrow x x,
      (∀ x, band x 0 = ident x) ∧
      (∀ x u v, band x (u+v) = comp (band x u) (band x v)) ∧
      (∀ x y (a : Arrow x y) u, comp (band x u) a = comp a (band y u)) ∧
      (∀ x u, conjArrow (band x u) = band (x+1) u)) ∧
    (∀ x : Sheet, IsEmpty (RealDatum x)) := by sorry
end OMA.S_mo_479387
