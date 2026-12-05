import Mathlib

/-!
# Cogenerators in a triangulated category

Source: https://mathoverflow.net/questions/417227 (Sun YongLiang, 2 March 2022)
Credit: @sobrien032

Question. “My question is, assume $f:M\to N$ is a morphism and
$Hom(f,X[i])=0,i\in\mathbb{Z}$, then do we have $f=0$ in this case?
Here $Hom(f,X): Hom(N,X)\to Hom(M,X)$ is induced by $f$.”

`main` states the affirmative claim for every triangulated category and every cogenerator
in the sense specified in the question.

Conventions:
* Mathlib's `Pretriangulated` and `IsTriangulated` encode the triangulated structure,
  with the requisite zero object, preadditive structure and additive integer shifts.
  Objects and morphisms use a common, arbitrary successor universe. Any locally small
  triangulated category has this presentation after lifting objects and morphisms to a
  common larger universe, with its triangulation transported along the equivalence.
  The functor `[1]` is the shift at `1 : ℤ` and `X[i]` is `X⟦i⟧`.
* The cogenerator condition is quantified over every object `Y` and every integer shift.
  The Hom group is zero precisely when its underlying type is a subsingleton, since it
  has a zero morphism. The assertion `Y = 0` means that `Y` is a zero object.
* The induced Hom map is zero exactly when `f ≫ g = 0` for every `g : N ⟶ X⟦i⟧`.
  All mathematical content of the question is included.
-/

namespace OMA.S_mo_417227

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

theorem main :
    ∀ (T : Type (u + 1)) [Category.{u + 1} T] [HasZeroObject T] [Preadditive T]
      [HasShift T ℤ] [∀ i : ℤ, (shiftFunctor T i).Additive] [Pretriangulated T]
      [IsTriangulated T] (X : T),
      (∀ Y : T, (∀ i : ℤ, Subsingleton (Y ⟶ X⟦i⟧)) → IsZero Y) →
      ∀ (M N : T) (f : M ⟶ N), (∀ (i : ℤ) (g : N ⟶ X⟦i⟧), f ≫ g = 0) → f = 0 := by
  sorry

end OMA.S_mo_417227
