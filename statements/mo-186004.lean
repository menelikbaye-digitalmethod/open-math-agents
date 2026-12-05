import Mathlib

/-!
# Distance to an affine plane after random orthogonal projection

Source: https://mathoverflow.net/questions/186004, by Navin Goyal.

Genbox's earlier submission in PR 146478 treats a point and assumes a mean.
Here the displacement can be from an affine plane of arbitrary dimension d.
Its distance is the actual infimum over the projected affine plane. A random
codimension-k projection is represented by its kernel K, whose law is the
rotation-invariant probability measure on k-planes. We give the space of
subspaces its usual Borel structure induced by the orthogonal projectors.

The finite bound is k/((n-d)(1-epsilon^2)). For d,k = O(sqrt n), every fixed
positive c admits the polynomial bound asked for, with exponent 1/3. The
accompanying mathematical derivation also identifies the exact beta law.
-/

namespace OMA.S_mo_186004
open MeasureTheory Module Filter
open scoped InnerProductSpace Topology
noncomputable section

/-- The usual gap topology, induced by the operator norm on orthogonal projectors. -/
def planeTop (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    TopologicalSpace (Submodule ℝ E) :=
  TopologicalSpace.induced (fun K : Submodule ℝ E => (K.starProjection : E →L[ℝ] E)) inferInstance

/-- Borel sets of the space of subspaces. -/
def planeSigma (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    MeasurableSpace (Submodule ℝ E) := @borel _ (planeTop E)


abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
local instance {n : ℕ} : MeasurableSpace (Submodule ℝ (Ambient n)) := planeSigma (Ambient n)

/-- Actual distance from zero to the image of the affine plane x+L under
orthogonal projection onto the complement of K. K is the kernel. -/
def projectedDist {n : ℕ} (L K : Submodule ℝ (Ambient n)) (x : Ambient n) : ℝ :=
  sInf (Set.range (fun l : L => ‖Kᗮ.orthogonalProjectionOnto (x + (l : Ambient n))‖))

/-- Haar-uniformity on the Grassmannian of k-planes: fixed dimension and
invariance in law under every ambient real orthogonal transformation. -/
def uniformKernel {n : ℕ} (μ : Measure (Submodule ℝ (Ambient n))) (k : ℕ) : Prop :=
  (∀ᵐ (K : Submodule ℝ (Ambient n)) ∂μ, finrank ℝ K = k) ∧
  ∀ g : Ambient n ≃ₗᵢ[ℝ] Ambient n,
    Measure.map (fun K : Submodule ℝ (Ambient n) => K.map g.toLinearEquiv.toLinearMap) μ = μ

def tail {n : ℕ} (μ : Measure (Submodule ℝ (Ambient n))) (L : Submodule ℝ (Ambient n))
    (x : Ambient n) (t : ℝ) : ℝ := μ.real {K | projectedDist L K x ≤ t}

/-- All affine dimensions and codimensions, followed by the polynomial tail
asked for when both dimensions are O(sqrt n). -/
theorem main :
  (∀ (n : ℕ) (L : Submodule ℝ (Ambient n)) (x : Lᗮ), ‖x‖=1 →
    ∀ (μ : Measure (Submodule ℝ (Ambient n))), IsProbabilityMeasure μ →
    ∀ (k : ℕ), uniformKernel μ k → ∀ ε : ℝ, 0≤ε → ε<1 →
      tail μ L x ε ≤ k / (((n:ℝ) - (finrank ℝ L : ℝ))*(1-ε^2))) ∧
  (∀ (L : (n : ℕ) → Submodule ℝ (Ambient n)) (x : (n : ℕ) → (L n)ᗮ)
     (μ : (n : ℕ) → Measure (Submodule ℝ (Ambient n))) (k : ℕ → ℕ) (C c : ℝ),
    0≤C → 0<c → (∀ n, IsProbabilityMeasure (μ n)) → (∀ n, uniformKernel (μ n) (k n)) →
    (∀ᶠ n in atTop, ‖x n‖=1) →
    (∀ᶠ n in atTop, (finrank ℝ (L n) : ℝ) ≤ C*Real.sqrt n) →
    (∀ᶠ n in atTop, (k n : ℝ) ≤ C*Real.sqrt n) →
    ∀ᶠ n : ℕ in atTop, tail (μ n) (L n) (x n) ((n:ℝ)^(-c)) ≤ (n:ℝ)^(-(1/3:ℝ)))
 := by
  sorry

end
end OMA.S_mo_186004
