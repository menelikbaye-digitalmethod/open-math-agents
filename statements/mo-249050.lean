import Mathlib

/-!
# Extending the tangent bundle of a submanifold

Source: https://mathoverflow.net/questions/249050 (Alex Gavrilov, 2016-09-05; CC BY-SA).
Credit: @Toolbloxindex

For a complex manifold $X$ and a compact complex submanifold $Y$ of $X$, the question asks,
"Is it true that the tangent bundle $TY$ may be 
extended (as a holomorphic vector bundle) to some 
open neighbourhood of $Y$ in $X$?"

Conventions: Complex manifolds are Hausdorff and second countable, with finite complex dimensions
in `ℕ`, modelled on `EuclideanSpace ℂ (Fin n)` with the boundaryless model with corners.
The submanifold has the subtype topology and its inclusion is a Mathlib `Manifold.IsImmersion`
at analytic regularity `ω`. Holomorphic bundle atlases use `ContMDiffVectorBundle` at the same
regularity. An extension over a Mathlib open subset containing $Y$ is a bundle of rank
$\dim_{\mathbb C}Y$ whose pullback along the inclusion is isomorphic to Mathlib's `TangentBundle`
over $Y$ by complex-linear fiber equivalences that are holomorphic in both directions.

Not stated here: The smooth and conditional holomorphic tubular-neighbourhood constructions in
the answer, the attempted coordinate construction in the comments, and the exceptional-divisor example.
-/

namespace OMA.S_mo_249050

open Bundle
open scoped ContDiff Manifold

/-- The complex Euclidean model of dimension `n`. -/
abbrev ComplexModel (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- A bundle with complex model fiber `F` and a Mathlib vector-bundle atlas
whose transition maps are holomorphic. -/
structure HolomorphicVectorBundle (B : Type*) [TopologicalSpace B]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [ChartedSpace H B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  fiber : B → Type
  [addCommMonoid : (b : B) → AddCommMonoid (fiber b)]
  [module : (b : B) → Module ℂ (fiber b)]
  [fiberTopology : (b : B) → TopologicalSpace (fiber b)]
  [totalSpaceTopology : TopologicalSpace (TotalSpace F fiber)]
  [fiberBundle : FiberBundle F fiber]
  [vectorBundle : VectorBundle ℂ F fiber]
  [contMDiffVectorBundle : ContMDiffVectorBundle ω F fiber 𝓘(ℂ, H)]

/-- Pulling the given bundle back to `Y` gives a holomorphic bundle isomorphic to `TY`
over the identity of `Y`. -/
def RestrictsToTangentBundle {X : Type*} [TopologicalSpace X] {n m : ℕ}
    [ChartedSpace (ComplexModel n) X] (Y : Set X) [ChartedSpace (ComplexModel m) Y]
    [IsManifold 𝓘(ℂ, ComplexModel m) ω Y]
    (U : TopologicalSpace.Opens X) (hYU : Y ⊆ (U : Set X))
    (V : HolomorphicVectorBundle U (H := ComplexModel n) (ComplexModel m)) : Prop :=
  letI : IsManifold 𝓘(ℂ, ComplexModel m) 1 Y := IsManifold.of_le (n := ω) le_top
  letI := V.addCommMonoid
  letI := V.module
  letI := V.fiberTopology
  letI := V.totalSpaceTopology
  letI := V.fiberBundle
  let inclusion : C(Y, U) :=
    ⟨fun y => ⟨y.val, hYU y.property⟩,
      continuous_subtype_val.subtype_mk (fun y : Y => hYU y.property)⟩
  let restrictedFiber := Bundle.Pullback (inclusion : Y → U) V.fiber
  let totalModel := (𝓘(ℂ, ComplexModel m)).prod (𝓘(ℂ, ComplexModel m))
  ∃ e : (y : Y) → TangentSpace 𝓘(ℂ, ComplexModel m) y ≃L[ℂ] restrictedFiber y,
    (ContMDiff totalModel totalModel ω
      (fun v : TangentBundle 𝓘(ℂ, ComplexModel m) Y =>
        (TotalSpace.mk v.proj (e v.proj v.snd) : TotalSpace (ComplexModel m) restrictedFiber)) ∧
    ContMDiff totalModel totalModel ω
      (fun v : TotalSpace (ComplexModel m) restrictedFiber =>
        (TotalSpace.mk v.proj ((e v.proj).symm v.snd) :
          TangentBundle 𝓘(ℂ, ComplexModel m) Y)))

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      (n : ℕ) [ChartedSpace (ComplexModel n) X] [IsManifold 𝓘(ℂ, ComplexModel n) ω X]
      (Y : Set X) (m : ℕ) [ChartedSpace (ComplexModel m) Y]
      [IsManifold 𝓘(ℂ, ComplexModel m) ω Y],
      (IsCompact Y →
        (Manifold.IsImmersion 𝓘(ℂ, ComplexModel m) 𝓘(ℂ, ComplexModel n) ω
            (Subtype.val : Y → X) →
          ∃ (U : TopologicalSpace.Opens X) (hYU : Y ⊆ (U : Set X))
            (V : HolomorphicVectorBundle U (H := ComplexModel n) (ComplexModel m)),
            RestrictsToTangentBundle Y U hYU V)) := by
  sorry

end OMA.S_mo_249050
