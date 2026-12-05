import Mathlib

/-!
# Safe homotopies of surfaces in three-space

Source: https://mathoverflow.net/questions/496032.

A continuous unit normal along a smooth family of immersions encodes a coherent
orientation of the surface. Reversing that orientation reverses every normal and
does not change equality of normals. Two coincident image points from distinct
surface points form a dangerous self-tangency exactly when their oriented
normals agree. The conclusion is a homotopy through smooth embeddings.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_496032

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]

/-- Smoothness on the time strip `[0,1] × S`. -/
def SmoothFamily (F : ℝ → S → E3) : Prop :=
  ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
    (fun p : ℝ × S => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ)

/-- All surface differentials are injective. -/
def IsImmersion (f : S → E3) : Prop :=
  ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f ∧
    ∀ x, Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x)

/-- A smooth regular homotopy admitting a coherent normal with no dangerous tangencies. -/
def SafeFamily (F : ℝ → S → E3) : Prop :=
  SmoothFamily F ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, IsImmersion (F t)) ∧
  ∃ ν : ℝ → S → E3,
    ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : S, ‖ν t x‖ = 1 ∧
      ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : S,
      x ≠ y → F t x = F t y → ν t x ≠ ν t y

theorem main : ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Topology.IsEmbedding (F 0) →
    Topology.IsEmbedding (F 1) →
    ∃ H : ℝ → S → E3, SmoothFamily H ∧ H 0 = F 0 ∧ H 1 = F 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, IsImmersion (H t) ∧ Topology.IsEmbedding (H t) := by
  sorry

end OMA.S_mo_496032
