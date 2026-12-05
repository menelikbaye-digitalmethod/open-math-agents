import Mathlib

/-! # Confusion about the proof of lemma 2.4.3 from Kapranov's Heisenberg doubles and derived categories
https://mathoverflow.net/questions/509992

Use the hereditary finitary category of finite abelian groups. In the Yoneda description,
a short exact sequence represents zero iff its quotient map has a section. Its pullback
along v splits iff v lifts to the middle term; dually its pushout along u splits iff u
extends to the middle term. We test even the simultaneous vanishing criterion for the
off-diagonal block in the stabilizer, with u and v coming from the same four-term sequence.
-/
namespace OMA.S_mo_509992

def ExactAt {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) : Prop := ∀ y, g y = 0 ↔ ∃ x, f x = y

theorem main : ∀ (M B A N E : Type) [AddCommGroup M] [AddCommGroup B]
    [AddCommGroup A] [AddCommGroup N] [AddCommGroup E]
    [Finite M] [Finite B] [Finite A] [Finite N] [Finite E]
    (u : M →+ B) (φ : B →+ A) (v : A →+ N)
    (i : M →+ E) (p : E →+ N),
    Function.Injective u → ExactAt u φ → ExactAt φ v → Function.Surjective v →
    Function.Injective i → ExactAt i p → Function.Surjective p →
    (∃ l : A →+ E, p.comp l = v) → (∃ r : E →+ B, r.comp i = u) →
    ∃ s : N →+ E, p.comp s = AddMonoidHom.id N := by sorry

end OMA.S_mo_509992
