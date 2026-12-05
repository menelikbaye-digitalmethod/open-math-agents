import Mathlib

/-!
# Indecomposable objects in iterated functor categories

Source: https://mathoverflow.net/questions/415149
Credit: @Andyi955

Let O be a discrete valuation ring with uniformizer pi and finite residue field F_q = O / (pi),
and write O_r = O / (pi^r) for a fixed integer r >= 2. Define inductively:
- C_1 = O_r-mod, the category of finitely generated left O_r-modules;
- C_{n+1} = Fun_{O_r}(C_n, O_r-mod), the category of all O_r-linear additive functors from C_n
  to O_r-mod (not necessarily exact).

The source asks whether for every n >= 1, C_n has only finitely many isomorphism classes of
indecomposable objects (and whether every indecomposable object X in C_n satisfies
End_{C_n}(X) ≅ O_a for some a <= r). Here `main` formalizes the primary question asking whether
every C_n has only finitely many isomorphism classes of indecomposable objects.

Readings. Since O is a discrete valuation ring, (pi^r) = (maximalIdeal O)^r independently of
the choice of uniformizer. `FGMod R` is C_1 (finitely generated left R-modules in universe 0),
and `IteratedFunCat R n` is C_{n+2} (with `n = 0` giving C_2, `n = 1` giving C_3, `n = 2` giving
C_4, etc.). An object X of a preadditive category is indecomposable if it is nonzero and cannot
be decomposed as a binary biproduct of two nonzero objects.
-/

namespace OMA.S_mo_415149

open CategoryTheory

universe u v

/-- The category of finitely generated left `R`-modules (in universe `0`). -/
abbrev FGMod (R : Type) [CommRing R] : Type 1 :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R => Module.Finite R M)

/-- The property of being an `R`-linear additive functor into `FGMod R`. -/
def LinearFunObj (R : Type) [CommRing R] {C : Type 1} [Category.{v} C]
    [Preadditive C] [Linear R C] : ObjectProperty (C ⥤ FGMod R) :=
  fun F => F.Additive ∧ F.Linear R

/-- The category of `R`-linear additive functors from `C` to `FGMod R`. -/
abbrev LinearFunCat (R : Type) [CommRing R] (C : Type 1) [Category.{v} C]
    [Preadditive C] [Linear R C] : Type (max 1 v) :=
  (LinearFunObj R (C := C)).FullSubcategory

/-- A bundled `R`-linear category in universe `(1, 1)`. -/
structure LinearCat (R : Type) [CommRing R] where
  Obj : Type 1
  cat : Category.{1} Obj
  preadd : @Preadditive Obj cat
  lin : @Linear R _ Obj cat preadd

instance (R : Type) [CommRing R] (C : LinearCat R) : Category.{1} C.Obj := C.cat
instance (R : Type) [CommRing R] (C : LinearCat R) : Preadditive C.Obj := C.preadd
instance (R : Type) [CommRing R] (C : LinearCat R) : Linear R C.Obj := C.lin

/-- The iterated functor categories `C_{n+2}`:
`IteratedFunCat R 0` is `C_2 = Fun_R(C_1, C_1)`, and
`IteratedFunCat R (n + 1)` is `C_{n+3} = Fun_R(C_{n+2}, C_1)`. -/
def IteratedFunCat (R : Type) [CommRing R] : ℕ → LinearCat R
  | 0 => ⟨LinearFunCat.{0} R (FGMod R), inferInstance, inferInstance, inferInstance⟩
  | n + 1 => ⟨LinearFunCat.{1} R (IteratedFunCat R n).Obj, inferInstance, inferInstance, inferInstance⟩

/-- An object `X` of a preadditive category is indecomposable if it is nonzero and whenever it is
isomorphic to a binary biproduct of `Y` and `Z`, at least one of `Y` or `Z` is a zero object. -/
def IsIndecomposable {C : Type u} [Category.{v} C] [Preadditive C] (X : C) : Prop :=
  ¬ Limits.IsZero X ∧
    ∀ (Y Z : C) (c : Limits.BinaryBicone Y Z),
      Nonempty (X ≅ c.pt) → Nonempty c.IsBilimit →
      Limits.IsZero Y ∨ Limits.IsZero Z

/-- A preadditive category has only finitely many isomorphism classes of indecomposable objects
if some finite set of objects represents every indecomposable object up to isomorphism. -/
def HasFinitelyManyIndecomposables (C : Type u) [Category.{v} C] [Preadditive C] : Prop :=
  ∃ s : Finset C, ∀ X : C, IsIndecomposable X → ∃ Y ∈ s, Nonempty (X ≅ Y)

theorem main :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [Finite (IsLocalRing.ResidueField O)] (r : ℕ), 2 ≤ r →
      HasFinitelyManyIndecomposables (FGMod (O ⧸ (IsLocalRing.maximalIdeal O ^ r))) ∧
      ∀ n : ℕ,
        HasFinitelyManyIndecomposables
          (IteratedFunCat (O ⧸ (IsLocalRing.maximalIdeal O ^ r)) n).Obj := by
  sorry

end OMA.S_mo_415149
