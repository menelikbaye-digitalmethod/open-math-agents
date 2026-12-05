import Mathlib

/-!
# The regular principal locus of a submersive momentum map

MathOverflow question 239261 asks whether the inverse image of the open dense locus
of regular values with principal orbit type is open and dense. Here the domain is
the regular part of the original manifold and the target is the manifold image
of the equivariant momentum map. We use the stated submersion hypothesis onto
that image and the given open dense principal orbit type.
https://mathoverflow.net/questions/239261
-/

open Function Manifold Set
open scoped ContDiff Manifold

namespace OMA.S_mo_239261

def principalLocus {G W : Type*} [Group G] [MulAction G W] (H : Subgroup G) : Set W :=
  {y | ∃ g : G, MulAction.stabilizer G y = H.map (MulAut.conj g).toMonoidHom}

variable {E F HM HW M W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HM] [TopologicalSpace HW]
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace W] [ChartedSpace HW W]

def regularPrincipalValues {G : Type*} [Group G] [MulAction G W]
    (I : ModelWithCorners ℝ E HM) (J : ModelWithCorners ℝ F HW)
    (Φ : M → W) (H : Subgroup G) : Set W :=
  {y | (∀ x, Φ x = y → IsSubmersionAt I J ∞ Φ x) ∧ y ∈ principalLocus H}

theorem main :
    ∀ {G : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MulAction G M] [MulAction G W] [ProperSMul G M] [ProperSMul G W]
    (I : ModelWithCorners ℝ E HM) (J : ModelWithCorners ℝ F HW)
    [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ W]
    (Φ : M → W) (H : Subgroup G)
    (_hEquivariant : ∀ (g : G) (x : M), Φ (g • x) = g • Φ x)
    (_hImage : Surjective Φ) (hSub : IsSubmersion I J ∞ Φ)
    (hOpen : IsOpen (principalLocus H : Set W)) (hDense : Dense (principalLocus H : Set W)),
    IsOpen (Φ ⁻¹' regularPrincipalValues I J Φ H) ∧
      Dense (Φ ⁻¹' regularPrincipalValues I J Φ H) := by
  sorry

end OMA.S_mo_239261
