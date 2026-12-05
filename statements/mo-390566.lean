import Mathlib

/-! # When representations of reductive Lie group in a Banach space and in its Garding space have the same length?
Source: https://mathoverflow.net/questions/390566

Length is topological length: the supremum of the numbers of strict inclusions in finite chains of closed invariant subspaces. The precise sufficient condition is a common smoothing approximate identity continuous from the Banach space into the smooth-vector topology, with each regularization in the closed linear orbit span in the corresponding topology. These are the conditions to check for convolution with smooth compactly supported approximate identities. The topology on the space of all smooth vectors is a parameter, to be instantiated with the Gårding topology.
-/
namespace OMA.S_mo_390566

/-- The poset of closed invariant subspaces of a representation. -/
def ClosedInv {G X : Type*} [Monoid G] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (r : G →* (X →ₗ[ℝ] X)) :=
  {W : Submodule ℝ X // IsClosed (W : Set X) ∧ ∀ g x, x ∈ W → r g x ∈ W}

instance {G X : Type*} [Monoid G] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (r : G →* (X →ₗ[ℝ] X)) : PartialOrder (ClosedInv r) :=
  inferInstanceAs (PartialOrder (Subtype _))

/-- Number of strict steps, or infinity if the numbers are unbounded. -/
noncomputable def topLength {P : Type*} [PartialOrder P] : ℕ∞ :=
  ⨆ n : ℕ, ⨆ (_ : Nonempty (Fin (n + 1) ↪o P)), (n : ℕ∞)

open scoped Manifold ContDiff Topology

theorem main :
    ∀ {G E V S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [ChartedSpace E G] [IsManifold (𝓘(ℝ, E)) ∞ G]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [AddCommGroup S] [Module ℝ S] [TopologicalSpace S],
    ∀ (r : G →* (V →ₗ[ℝ] V)) (s : G →* (S →ₗ[ℝ] S))
      (j : S →ₗ[ℝ] V),
    Function.Injective j → Continuous j →
    Continuous (fun p : G × V => r p.1 p.2) →
    (∀ g x, j (s g x) = r g (j x)) →
    (∀ v, v ∈ Set.range j ↔ ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, V)) ∞ (fun g => r g v)) →
    ∀ (A : ℕ → V →ₗ[ℝ] S), (∀ n, Continuous (A n)) →
    (∀ v, Filter.Tendsto (fun n => j (A n v)) Filter.atTop (𝓝 v)) →
    (∀ x, Filter.Tendsto (fun n => A n (j x)) Filter.atTop (𝓝 x)) →
    (∀ n v, j (A n v) ∈ closure (↑(Submodule.span ℝ (Set.range (fun g => r g v))) : Set V)) →
    (∀ n x, A n (j x) ∈ closure (↑(Submodule.span ℝ (Set.range (fun g => s g x))) : Set S)) →
    topLength (P := ClosedInv r) = topLength (P := ClosedInv s) := by sorry
end OMA.S_mo_390566
