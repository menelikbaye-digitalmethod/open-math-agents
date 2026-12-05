import Mathlib

/-!
# Multiplication map by a ring element on an object vs. all its suspensions in singularity category

Source: https://mathoverflow.net/questions/457366
Credit: @Andyi955

Let `R` be a commutative Noetherian ring, `D^b(R)` the bounded derived category of finitely
generated `R`-modules, and `D_sg(R) := D^b(R) / D^perf(R)` the singularity category. Suppose
`r ∈ R` and `X ∈ D_sg(R)` satisfy that the multiplication-by-`r` morphism `X → X` is zero in
`D_sg(R)`. The question asks whether for every `n ∈ ℤ`, the multiplication-by-`r` morphism
`Σ^n X → Σ^n X` is also zero in `D_sg(R)`.

Modelling choices:
* `FGModuleCat.{u} R` is the abelian `R`-linear category of finitely generated `R`-modules over
  a commutative Noetherian ring `R : Type u`.
* `BoundedDerivedCategory R` is `DerivedCategory.Bounded (FGModuleCat.{u} R)`, equipped with the
  canonical `HasDerivedCategory.standard` model.
* `perfectComplexes R` is `D^perf(R)`, defined as the smallest strictly full thick triangulated
  subcategory of `D^b(R)` (closed under isomorphisms, shifts, distinguished triangles, and
  retracts / direct summands) containing the free rank-one module `R` concentrated in degree `0`.
  Over any commutative Noetherian ring `R`, this coincides with the full subcategory of objects
  isomorphic in `D^b(R)` to bounded complexes of finitely generated projective `R`-modules.
* `SingularityCategory R` is the Verdier quotient `(perfectComplexes R).trW.Localization`, which
  automatically inherits its triangulated structure, `ℤ`-shift `Σ^n = shiftFunctor _ n`, and
  `R`-linear structure from Mathlib's triangulated and linear localization machinery.
* The multiplication-by-`r` endomorphism of `X` in `D_sg(R)` is `r • 𝟙 X`.
-/

namespace OMA.S_mo_457366

open CategoryTheory Limits ZeroObject

universe u

/-- Canonical derived category model for `FGModuleCat.{u} R`. -/
noncomputable instance instHasDerivedCategory (R : Type u) [CommRing R] [IsNoetherianRing R] :
    HasDerivedCategory.{u + 1} (FGModuleCat.{u} R) :=
  HasDerivedCategory.standard (FGModuleCat.{u} R)

/-- The bounded derived category `D^b(R)` of finitely generated `R`-modules. -/
abbrev BoundedDerivedCategory (R : Type u) [CommRing R] [IsNoetherianRing R] :=
  DerivedCategory.Bounded (FGModuleCat.{u} R)

/-- The free rank-one `R`-module concentrated in cohomological degree `0` inside `D^b(R)`. -/
noncomputable def freeRankOne (R : Type u) [CommRing R] [IsNoetherianRing R] :
    BoundedDerivedCategory R :=
  ⟨(DerivedCategory.singleFunctor (FGModuleCat.{u} R) 0).obj (FGModuleCat.of R R),
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

/-- The thick triangulated subcategory `D^perf(R)` of perfect complexes in `D^b(R)`, defined as
the smallest strictly full triangulated subcategory containing `R` in degree `0` and closed under
retracts (direct summands). -/
def perfectComplexes (R : Type u) [CommRing R] [IsNoetherianRing R] :
    ObjectProperty (BoundedDerivedCategory R) :=
  fun X =>
    ∀ (Q : ObjectProperty (BoundedDerivedCategory R)),
      Q.IsClosedUnderIsomorphisms →
      Q.IsTriangulated →
      (∀ {A B : BoundedDerivedCategory R}, Retract A B → Q B → Q A) →
      Q (freeRankOne R) →
      Q X

instance (R : Type u) [CommRing R] [IsNoetherianRing R] :
    (perfectComplexes R).IsClosedUnderIsomorphisms where
  of_iso e hX Q hIso hTri hRet hR :=
    hIso.of_iso e (hX Q hIso hTri hRet hR)

instance (R : Type u) [CommRing R] [IsNoetherianRing R] :
    (perfectComplexes R).IsTriangulated where
  exists_zero :=
    ⟨0, isZero_zero _, fun Q hIso hTri _ _ => by
      obtain ⟨Z, hZ, hQZ⟩ := hTri.exists_zero
      exact hIso.of_iso (hZ.iso (isZero_zero _)) hQZ⟩
  isStableUnderShiftBy n :=
    ⟨fun X hX Q hIso hTri hRet hR =>
      (hTri.isStableUnderShiftBy n).le_shift X (hX Q hIso hTri hRet hR)⟩
  ext₂' T hT h₁ h₃ :=
    ObjectProperty.le_isoClosure _ _ fun Q hIso hTri hRet hR =>
      @ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ _ _ _ _ _ Q
        hTri.toIsTriangulatedClosed₂ hIso T hT
        (h₁ Q hIso hTri hRet hR) (h₃ Q hIso hTri hRet hR)

/-- The singularity category `D_sg(R) := D^b(R) / D^perf(R)`, realized as the Verdier localization
of `D^b(R)` at the thick triangulated subcategory of perfect complexes. -/
abbrev SingularityCategory (R : Type u) [CommRing R] [IsNoetherianRing R] :=
  (perfectComplexes R).trW.Localization

/-- MathOverflow 457366: if multiplication by `r ∈ R` is zero on an object `X` of the singularity
category `D_sg(R)`, then multiplication by `r` is zero on every suspension `Σ^n X` (`n ∈ ℤ`). -/
theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (r : R) (X : SingularityCategory R),
      r • 𝟙 X = 0 →
      ∀ n : ℤ, r • 𝟙 ((shiftFunctor (SingularityCategory R) n).obj X) = 0 := by
  sorry

end OMA.S_mo_457366
