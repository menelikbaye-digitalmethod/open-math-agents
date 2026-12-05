import Mathlib

/-!
Source https://mathoverflow.net/questions/62762 (Stephan).

The question asks whether the condition that every finitely generated free module is
co-Hopfian is independent of the choice of left or right modules. Every such module
is isomorphic to a tuple space of some finite rank. Endomorphisms of a free left
module act by right multiplication of row vectors, and endomorphisms of a free
right module act by left multiplication of column vectors. A co-Hopfian module
has the property that every injective endomorphism is surjective.
-/

namespace OMA.S_mo_62762

def LeftCoHopfianForFree (R : Type) [Ring R] : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
    Function.Injective (fun v => Matrix.vecMul v A) →
      Function.Surjective (fun v => Matrix.vecMul v A)

def RightCoHopfianForFree (R : Type) [Ring R] : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
    Function.Injective (fun v => Matrix.mulVec A v) →
      Function.Surjective (fun v => Matrix.mulVec A v)

theorem main :
    ∀ (R : Type) [Ring R], LeftCoHopfianForFree R ↔ RightCoHopfianForFree R := by
  sorry

end OMA.S_mo_62762
