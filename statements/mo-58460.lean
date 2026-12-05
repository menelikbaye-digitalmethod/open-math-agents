import Mathlib

/-!
# Fundamental group embeddings in smooth aspherical manifolds

Source: https://mathoverflow.net/questions/58460 (user6976, 2011-03-14; CC BY-SA).
Credit: @Toolbloxindex

For every finite two-dimensional aspherical complex, the question asks for a closed smooth
Riemannian aspherical manifold into which the complex maps injectively on fundamental groups.
Can we get a closed smooth (Riemannian) aspherical manifold where $C$ $\pi_1$-embeds?

Conventions: The source complex is a path-connected Hausdorff space equipped with a finite Mathlib
CW structure on its whole carrier. Exactly two-dimensional means there is a two-cell and there
are no cells in higher natural-number dimensions. Asphericity means all homotopy groups of
degree at least two are trivial at every basepoint. The target is path-connected, compact,
Hausdorff and second countable, with charts modeled on a full finite-dimensional real Euclidean
space, a smooth compatible atlas, and a smooth Riemannian metric on its tangent bundle.
The target dimension is existentially quantified over the natural numbers. The fundamental group
injection is induced by a continuous map at a basepoint and its image.

Not stated here: The regular-neighborhood and reflection-group construction in the question,
or the comments on manifolds with corners, dimension four, and the universal cover of the
reflection-group construction.
-/

open scoped Manifold ContDiff
open Topology

namespace OMA.S_mo_58460

/-- All higher homotopy groups of a space are trivial at every basepoint. -/
def Aspherical (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), (2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x))

/-- The given CW structure has at least one two-cell and no cells in higher dimensions. -/
def HasDimensionTwo (X : Type*) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] : Prop :=
  Nonempty (Topology.CWComplex.cell (Set.univ : Set X) 2) ∧
    ∀ n : ℕ, (2 < n → IsEmpty (Topology.CWComplex.cell (Set.univ : Set X) n))

universe u

theorem main :
    ∀ (C : Type u) [TopologicalSpace C] [T2Space C] [PathConnectedSpace C]
      [CWComplex (Set.univ : Set C)] [CWComplex.Finite (Set.univ : Set C)],
      (HasDimensionTwo C → (Aspherical C →
        ∃ (d : ℕ) (M : Type u) (_ : TopologicalSpace M)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M),
          CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ PathConnectedSpace M ∧
            Nonempty (Bundle.ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
              (fun x : M => TangentSpace (𝓡 d) x)) ∧ Aspherical M ∧
            ∃ (f : ContinuousMap C M) (x : C), Function.Injective (FundamentalGroup.map f x))) := by sorry

end OMA.S_mo_58460
