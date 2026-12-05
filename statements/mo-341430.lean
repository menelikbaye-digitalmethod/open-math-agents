import Mathlib

/-! # Can one embed a group scheme into a locally constant one such that the quotient exists?
https://mathoverflow.net/questions/341430

Counterexample over Spec k: the flat additive group Spec k[X]. On the one-point
base, Zariski locally constant means constant; the constant group with value D
has underlying scheme the coproduct below. There is not even a closed immersion
of underlying schemes, independently of compatibility with multiplication or the quotient.
-/
namespace OMA.S_mo_341430
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (D : Type) [Group D],
    ¬ ∃ f : Spec (CommRingCat.of (Polynomial k)) ⟶ ∐ (fun _ : D => Spec (CommRingCat.of k)), IsClosedImmersion f := by sorry
end OMA.S_mo_341430
