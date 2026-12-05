import Mathlib

/-!
# Relational blow-ups and full homomorphisms

Manuel Bodirsky and Santiago Guzmán Pro, *On the Computational Power of
Extensional ESO*, the blow-up characterization in Section 5.1.
https://arxiv.org/abs/2511.08515

A structure A is isomorphic to a blow-up of B exactly when there is a
surjection A → B that preserves and reflects every relation. The blow-up
condition requires an embedded copy of B and a twin in that copy for
each element outside it.
-/

namespace OMA.S_arxiv_2511_08515

open FirstOrder
open scoped FirstOrder

def IsFull {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]
    (f : A → B) : Prop :=
  ∀ {n} (r : L.Relations n) (x : Fin n → A),
    Language.Structure.RelMap r (f ∘ x) ↔ Language.Structure.RelMap r x

/-- Equality is allowed in this relation. Outside the copy, the two elements differ. -/
def Indistinguishable {L : Language} {A : Type*} [L.Structure A] (a b : A) : Prop :=
  ∀ {n} (r : L.Relations n) (x : Fin n → A) (i : Fin n),
    Language.Structure.RelMap r (Function.update x i a) ↔ Language.Structure.RelMap r (Function.update x i b)

theorem main : ∀ (L : Language) [L.IsRelational]
    (A B : Type*) [L.Structure A] [L.Structure B],
    (∃ f : A → B, Function.Surjective f ∧ IsFull (L := L) f) ↔
      ∃ e : B ↪[L] A, ∀ a : A, a ∉ Set.range e →
        ∃ b : B, Indistinguishable (L := L) a (e b) := by
  sorry

end OMA.S_arxiv_2511_08515
