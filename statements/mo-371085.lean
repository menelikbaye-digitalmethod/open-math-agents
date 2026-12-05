import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Characteristic dependence of isomorphism for bound quiver algebras

Source: https://mathoverflow.net/questions/371085
Credit: @tewald2024

The main existence question includes characteristic zero as a possible exception.
The quiver and its two presentations are chosen before the field. Paths are read
from left to right. The follow-up about finite representation type and the
penny-farthing example are separate questions in the source.
-/

namespace OMA.S_mo_371085

structure FiniteQuiver where
  vertices : ℕ
  arrows : ℕ
  source : Fin arrows → Fin vertices
  target : Fin arrows → Fin vertices

abbrev Word (q : FiniteQuiver) := Fin q.vertices × List (Fin q.arrows)

def follows (q : FiniteQuiver) : Fin q.vertices → List (Fin q.arrows) → Prop
  | _, [] => True
  | v, a :: rest => q.source a = v ∧ follows q (q.target a) rest

abbrev Relations (q : FiniteQuiver) := Set (Word q →₀ ℤ)

def signedPaths (q : FiniteQuiver) (s : Relations q) : Prop :=
  ∀ r ∈ s, ∀ w ∈ r.support,
    follows q w.1 w.2 ∧ 2 ≤ w.2.length ∧ (r w = 1 ∨ r w = -1)

abbrev Symbols (q : FiniteQuiver) := Fin q.vertices ⊕ Fin q.arrows
abbrev Free (q : FiniteQuiver) (K : Type) [Field K] := FreeAlgebra K (Symbols q)

def vertex (q : FiniteQuiver) (K : Type) [Field K] (v : Fin q.vertices) : Free q K :=
  FreeAlgebra.ι K (Sum.inl v)

def arrow (q : FiniteQuiver) (K : Type) [Field K] (a : Fin q.arrows) : Free q K :=
  FreeAlgebra.ι K (Sum.inr a)

def pathWord (q : FiniteQuiver) (K : Type) [Field K] (w : Word q) : Free q K :=
  vertex q K w.1 * (w.2.map (arrow q K)).prod

/-- Present the path algebra by orthogonal vertex idempotents summing to one,
and arrows with their specified endpoints. Then impose the signed relations. -/
def equations (q : FiniteQuiver) (s : Relations q) (K : Type) [Field K]
    (x y : Free q K) : Prop :=
  (x = ∑ v, vertex q K v) ∧ y = 1 ∨
  (∃ v w, x = vertex q K v * vertex q K w ∧
    y = (if v = w then vertex q K v else 0)) ∨
  (∃ a, x = vertex q K (q.source a) * arrow q K a * vertex q K (q.target a) ∧
    y = arrow q K a) ∨
  (∃ r ∈ s, x = r.sum (fun w n => n • pathWord q K w) ∧ y = 0)

abbrev BoundAlgebra (q : FiniteQuiver) (s : Relations q) (K : Type) [Field K] :=
  RingQuot (equations q s K)

/-- The signed relations already lie in the square of the arrow ideal. The
other admissibility condition is that every path of some fixed length dies. -/
def nilpotentArrows (q : FiniteQuiver) (s : Relations q) (K : Type) [Field K] : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ w : Word q, follows q w.1 w.2 → w.2.length = N →
    RingQuot.mkRingHom (equations q s K) (pathWord q K w) = 0

theorem main :
    ∀ X : Finset ℕ, (∀ p ∈ X, p = 0 ∨ Nat.Prime p) →
      ∃ (q : FiniteQuiver) (s t : Relations q),
        signedPaths q s ∧ signedPaths q t ∧
        ∀ (K : Type) [Field K], nilpotentArrows q s K ∧ nilpotentArrows q t K ∧
          (Nonempty (BoundAlgebra q s K ≃ₐ[K] BoundAlgebra q t K) ↔ ringChar K ∉ X) := by
  sorry

end OMA.S_mo_371085
