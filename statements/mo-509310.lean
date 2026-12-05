import Mathlib
/-! # Higher Chow groups of singular scheme over Z
https://mathoverflow.net/questions/509310

Test arbitrary contravariant functoriality extending flat pullback on the
codimension-zero, simplex-degree-zero groups. Restrict to spectra of finite
local F₂-algebras with residue F₂, presented by an augmentation with nil
kernel. Their cycle group is ℤ on the unique reduced point. Over Spec F₂
the structure map is flat and the pullback multiplicity is the length of
the algebra, i.e. log₂ of its cardinality (all simple factors have order 2).
-/
namespace OMA.S_mo_509310
abbrev k := ZMod 2
structure Obj where
  R : Type
  [ring : CommRing R]
  [alg : Algebra k R]
  [fin : Fintype R]
  aug : R →ₐ[k] k
  nilker : ∀ x, aug x = 0 → IsNilpotent x
instance (A : Obj) : CommRing A.R := A.ring
instance (A : Obj) : Algebra k A.R := A.alg
instance (A : Obj) : Fintype A.R := A.fin

def pt : Obj where
  R := k
  aug := AlgHom.id k k
  nilker := by intro x h; change x = 0 at h; simp [h]

abbrev Hom (A B : Obj) := A.R →ₐ[k] B.R

theorem main : ∃ P : ∀ {A B : Obj}, Hom A B → (ℤ →+ ℤ),
  (∀ A, P (A := A) (B := A) (AlgHom.id k A.R) = AddMonoidHom.id ℤ) ∧
  (∀ {A B C : Obj} (f : Hom A B) (g : Hom B C), P (A := A) (B := C) (g.comp f) = (P (A := B) (B := C) g).comp (P (A := A) (B := B) f)) ∧
  (∀ A (f : Hom pt A), P (A := pt) (B := A) f 1 = (Nat.log 2 (Fintype.card A.R) : ℤ)) := by sorry
end OMA.S_mo_509310
