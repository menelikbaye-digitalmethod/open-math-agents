import Mathlib

/-!
# MathOverflow 355337

Source: https://mathoverflow.net/questions/355337

Let `K` be a finitely generated extension of `ℚ` of transcendence degree
at least 1. If a projective variety `Y` over `ℚ` has no `K`-point, must
there exist a place of `K/ℚ` whose residue field `L` has strictly smaller
transcendence degree over `ℚ` and such that `Y` also has no `L`-point?
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_355337

/-- A valuation subring of `K` containing the image of `ℚ`. This is a
valuation ring of the extension `K / ℚ` in the sense of the source. -/
def ContainsRationals {K : Type} [Field K] [Algebra ℚ K] (V : ValuationSubring K) : Prop :=
  ∀ r : ℚ, algebraMap ℚ K r ∈ V

/-- A place of `K / ℚ` with residue field `L`, following the source:
a `ℚ`-algebra homomorphism from a valuation ring of `K / ℚ` to a field
`L` that vanishes on inverses of elements outside the valuation ring,
and is surjective so that `L` is exactly the residue field. -/
structure PlaceOverQ (K L : Type) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] where
  V : ValuationSubring K
  contains_rationals : ContainsRationals V
  toRingHom : V →+* L
  compatible :
    ∀ r : ℚ, toRingHom ⟨algebraMap ℚ K r, contains_rationals r⟩ = algebraMap ℚ L r
  map_inv_zero :
    ∀ x : K, ∀ hx : x ∉ V,
      toRingHom ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hx⟩ = 0
  surjective : Function.Surjective toRingHom

/-- An `F`-point of a scheme `Y` over `Spec ℚ`. -/
def HasPointOver {Y : Scheme} (w : Y ⟶ Spec (.of ℚ)) (F : Type) [Field F] [Algebra ℚ F] : Prop :=
  ∃ f : Spec (.of F) ⟶ Y,
    f ≫ w = Spec.map (CommRingCat.ofHom (algebraMap ℚ F))

/-- A scheme over `ℚ` that is a closed subscheme of some `Proj 𝒜`,
with structure morphism identified with `Spec ℚ`. This is the Mathlib
formulation of a projective scheme over `ℚ`. -/
def IsProjectiveOverQ {Y : Scheme} (w : Y ⟶ Spec (.of ℚ)) : Prop :=
  ∃ (σ A : Type) (_ : CommRing A) (_ : SetLike σ A) (_ : AddSubgroupClass σ A)
    (𝒜 : ℕ → σ) (_ : GradedRing 𝒜)
    (e : (𝒜 0 : Type) ≃+* ℚ)
    (i : Y ⟶ Proj 𝒜),
      IsClosedImmersion i ∧
        i ≫ Proj.toSpecZero 𝒜 =
          w ≫ Spec.map (CommRingCat.ofHom e.toRingHom)

theorem main :
    ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K],
      1 ≤ Algebra.trdeg ℚ K →
      ∀ (Y : Scheme) (w : Y ⟶ Spec (.of ℚ)),
        IsProjectiveOverQ w →
        ¬ HasPointOver w K →
        ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
          Nonempty (PlaceOverQ K L) ∧
            Algebra.trdeg ℚ L < Algebra.trdeg ℚ K ∧
            ¬ HasPointOver w L := by
  sorry

end OMA.S_mo_355337
