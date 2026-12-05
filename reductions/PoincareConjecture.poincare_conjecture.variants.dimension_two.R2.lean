import FormalConjectures.Millennium.Poincare
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_two.R2 of PoincareConjecture — dimension two
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The spherical-model route to the two-dimensional Poincare conjecture

A local homeomorphism out of the compact connected two-sphere onto a simply
connected base is a global homeomorphism: it is a covering map, and the lift of
the identity through a simply connected, locally path connected base is a
two-sided inverse. Hence the conjecture reduces to three independent steps:
putting a local spherical model on any compact simply connected surface, the
simple connectedness of the sphere itself, and the compactness of a surface
homotopy equivalent to the sphere.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2

open scoped ContinuousMap

/-- A local spherical model on a compact connected total space is a global one
when the base is simply connected. -/
private theorem compact_local_homeomorph_trivial
    {E B : Type*} [TopologicalSpace E] [T2Space E] [CompactSpace E] [ConnectedSpace E]
    [TopologicalSpace B] [T2Space B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} (hp : IsLocalHomeomorph p) : Nonempty (E ≃ₜ B) := by
  classical
  let cov : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hp
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) (p e₀) e₀ rfl
  have right (b : B) : p (s b) = b := congrFun hs b
  have left : (fun e => s (p e)) = id := by
    apply cov.eq_of_comp_eq (s.continuous.comp cov.continuous) continuous_id _ e₀ hs₀
    exact funext fun e => right (p e)
  exact ⟨{ toFun := p, invFun := s, left_inv := congrFun left, right_inv := right, continuous_toFun := cov.continuous, continuous_invFun := s.continuous }⟩

/-- Every compact simply connected surface carries a local spherical model. -/
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [SimplyConnectedSpace M] [CompactSpace M],
    ∃ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → M, IsLocalHomeomorph p

/-- The two-sphere is simply connected. -/
def H2 : Prop := SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A surface homotopy equivalent to the two-sphere is compact. -/
def H3 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (h : M ≃ₕ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), CompactSpace M

theorem main : H1 → H2 → H3 →
    type_of% @PoincareConjecture.poincare_conjecture.variants.dimension_two := by
  intro model sphereSc hcompact M _ _ _ h
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := sphereSc
  have hsc : SimplyConnectedSpace M := h.simplyConnectedSpace
  have hcomp : CompactSpace M := hcompact M h
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) 0 zero_le_one)
  obtain ⟨p, hp⟩ := model M
  have hlpc : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanSpace ℝ (Fin 2)) (M := M)
  have key : Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ M) :=
    compact_local_homeomorph_trivial hp
  exact ⟨key.some.symm⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2
