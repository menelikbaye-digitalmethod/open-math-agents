import Mathlib

/-!
# CW homotopy type of homeomorphism spaces of compact manifolds

Source: https://mathoverflow.net/questions/510865 (Absurdus, 2026-05-01; CC BY-SA).
Credit: @Toolbloxindex

The question “Is it also unknown, for a compact manifold $X$, whether $\mathrm{Homeo}(X)$ has CW homotopy type?” is stated as the proposition that for every compact topological manifold $X$, the space of self-homeomorphisms fixing the manifold boundary pointwise is homotopy equivalent to a CW complex.

Conventions: The dimension ranges over all $n : \mathbb{N}$. A compact manifold is a Hausdorff compact space with a Mathlib `ChartedSpace` structure over real Euclidean half-space for positive dimension and over real Euclidean $0$-space for dimension zero. Compactness and the local models give second countability. The boundary in positive dimension is Mathlib's `ModelWithCorners.boundary` for the half-space model. In dimension zero the boundary is empty. The subspace of self-homeomorphisms fixing it pointwise has the topology induced by Mathlib's compact-open topology on continuous self-maps. The CW space is a Hausdorff space whose whole carrier has a Mathlib `Topology.CWComplex` structure. The two spaces lie in the same universe. Homotopy equivalence is Mathlib's `ContinuousMap.HomotopyEquiv`.

Not stated here: The ANR question, the background claims for PL homeomorphisms and diffeomorphisms, and the separate follow-up about spheres and disks.
-/

namespace OMA.S_mo_510865

universe u

/-- The local model for a real topological manifold of dimension `n`, allowing boundary. -/
noncomputable def LocalModel (n : ℕ) : TopCat :=
  match n with
  | 0 => TopCat.of (EuclideanSpace ℝ (Fin 0))
  | k + 1 => TopCat.of (EuclideanHalfSpace (k + 1))

/-- The manifold boundary given by the frontier of the half-space in the local charts. -/
def manifoldBoundary (X : Type u) [TopologicalSpace X] :
    (n : ℕ) → [ChartedSpace (LocalModel n) X] → Set X
  | 0, _ => ∅
  | k + 1, charts =>
      letI : ChartedSpace (EuclideanHalfSpace (k + 1)) X := charts
      ModelWithCorners.boundary (I := modelWithCornersEuclideanHalfSpace (k + 1)) X

/-- Self-homeomorphisms of `X` fixing every point of `B`. -/
def BoundaryFixingHomeomorphs (X : Type u) [TopologicalSpace X] (B : Set X) :=
  {e : X ≃ₜ X // ∀ x ∈ B, e x = x}

/-- The compact-open topology inherited from the space of continuous self-maps. -/
instance (X : Type u) [TopologicalSpace X] (B : Set X) :
    TopologicalSpace (BoundaryFixingHomeomorphs X B) :=
  TopologicalSpace.induced (fun e => (⟨e.val, e.val.continuous⟩ : C(X, X)))
    ContinuousMap.compactOpen

theorem main :
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace (LocalModel n) X],
      ∃ (Y : Type u) (t : TopologicalSpace Y),
        letI := t
        T2Space Y ∧ Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧
          Nonempty (ContinuousMap.HomotopyEquiv
            (BoundaryFixingHomeomorphs X (manifoldBoundary X n)) Y) := by
  sorry

end OMA.S_mo_510865
