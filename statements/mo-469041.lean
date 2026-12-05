import Mathlib

/-!
# Koszul cohomology associated with a regular sequence

Source: https://mathoverflow.net/questions/469041 (Li Li, 14 April 2024)
Credit: @sobrien032

> Why are such $\psi_M^i$'s surjective by the regularity of the sequence $s_1,\cdots,s_r$?

`main` states that the canonical comparison maps are surjective in every nonnegative degree.

## Conventions

* `A` is a commutative local Noetherian ring, `M` is any `A`-module, and `ss` is an
  ordered list of generators of `I`. `Ideal.ofList ss` is the ideal they generate.
  `RingTheory.Sequence.IsRegular M ss` means successive injective multiplications on
  the preceding quotients of `M` with nonzero final quotient. The list may be empty.
  `Mod` is Mathlib's module category in a universe large enough for both the ring and
  the coefficient module. `ULift` places the rank-one free module and `A ⧸ I` there.
* `koszul ss` places the chain Koszul complex of free modules in cochain degrees `-r`
  through `0`, where `r` is the list length. For a head generator `s`, the mapping cone
  of multiplication by `s` on the tail complex uses the shifted summand for terms
  containing the head basis vector `e`. Its differential satisfies
  `d(e ∧ v) = s • v - e ∧ d(v)`. This is the standard alternating Koszul differential,
  with the signs omitted in the displayed formula in the question restored.
* The target is the derived-category Hom from `koszul ss` to `M` placed in degree
  zero and shifted by `i`. The bounded free Koszul complex computes this Hom by
  degree-`i` cohomology of its ordinary Hom complex into `M`. Pairing complementary
  exterior degrees using the ordered basis, with the degree signs for the Hom
  differential, identifies it with `H_{r-i}(K(ss; M))`. In particular it is zero for
  `i > r`, with `r-i` interpreted as an integer.
* `augmentation` is the quotient map in degree zero and the zero map in other
  degrees. `comparison` represents Mathlib's `Ext` by derived-category morphisms and
  precomposes with this augmentation. In degree zero this gives the stated Hom
  identification. Compatibility with the connecting maps gives the extension from
  degree zero in the question by uniqueness of morphisms out of the derived Hom
  delta functor. The request for an explanation is expressed as surjectivity.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Linear
open CochainComplex.HomComplex

namespace OMA.S_mo_469041

universe u v

open CochainComplex

variable {R : Type u} [CommRing R]

/-- The module category with room for both the ring and the coefficient module. -/
abbrev Mod (R : Type u) [CommRing R] := ModuleCat.{max u v} R

/-- The free Koszul complex, with homological degree `j` in cochain degree `-j`. -/
noncomputable def koszul : List R → CochainComplex (Mod.{u,v} R) ℤ
  | [] => (singleFunctor _ 0).obj (ModuleCat.of R (ULift.{v} R))
  | s :: ss => mappingCone (s • 𝟙 (koszul ss))

/-- The quotient ring viewed as a module in the same universe as the complex. -/
abbrev quotientModule (I : Ideal R) : Mod.{u,v} R :=
  ModuleCat.of R (ULift.{v} (R ⧸ I))

/-- The quotient projection between the lifted modules. -/
noncomputable def quotientMap (I : Ideal R) :
    ModuleCat.of R (ULift.{v} R) ⟶ quotientModule.{u,v} I :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    I.mkQ ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- The canonical map from the Koszul complex to the quotient in degree zero. -/
noncomputable def augmentation (I : Ideal R) : (ss : List R) → (∀ s ∈ ss, s ∈ I) →
    (koszul.{u,v} ss ⟶ (singleFunctor (Mod.{u,v} R) 0).obj (quotientModule I))
  | [], _ => (singleFunctor _ 0).map (quotientMap I)
  | s :: ss, hs => by
    let f := augmentation I ss (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    refine mappingCone.desc (s • 𝟙 _) 0 f ?_
    have hsmul : s • 𝟙 (quotientModule.{u,v} I) = 0 := by
      ext ⟨x⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (s * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right a (hs s List.mem_cons_self))
    have hsmul' : s • 𝟙 ((singleFunctor (Mod.{u,v} R) 0).obj (quotientModule I)) = 0 := by
      let F := singleFunctor (Mod.{u,v} R) 0
      change s • 𝟙 (F.obj (quotientModule I)) = 0
      calc
        _ = s • F.map (𝟙 (quotientModule I)) := by rw [F.map_id]
        _ = F.map (s • 𝟙 (quotientModule I)) := by rw [Functor.map_smul]
        _ = 0 := by rw [hsmul, Functor.map_zero]
    have hzero : (s • 𝟙 _) ≫ f = 0 := by
      rw [smul_comp, id_comp, ← comp_id f, ← comp_smul, hsmul', comp_zero]
    simp [hzero]

/-- Pullback along the canonical augmentation in the derived category. -/
noncomputable def comparison (I : Ideal R) (ss : List R) (hs : ∀ s ∈ ss, s ∈ I)
    (M : Mod.{u,v} R) (i : ℕ) :=
  letI := HasDerivedCategory.standard (Mod.{u,v} R)
  fun e : Abelian.Ext (quotientModule I) M i =>
    DerivedCategory.Q.map (augmentation.{u,v} I ss hs) ≫ Abelian.Ext.hom e

theorem main : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    ∀ (M : Mod.{u,v} A) (I : Ideal A) (ss : List A) (hI : I = Ideal.ofList ss),
      RingTheory.Sequence.IsRegular M ss → ∀ i : ℕ,
        Function.Surjective (comparison I ss (fun _ hs => hI.symm ▸ Ideal.subset_span hs) M i) := by
  sorry

end OMA.S_mo_469041
