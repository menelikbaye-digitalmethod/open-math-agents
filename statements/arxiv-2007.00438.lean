import Mathlib

/-!
# Globally hypoelliptic homogeneous abelian actions

Source: https://arxiv.org/abs/2007.00438, Conjecture 2
Credit: @OrcaWhisper
-/

namespace OMA.S_arxiv_2007_00438

open Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold

universe u v

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Compactly supported smooth real functions, with pointwise linear operations. -/
def testFunctions (n : ℕ) (M : Type v) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (E n) M] : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c f hf ↦ by
    refine ⟨?_, hf.2.smul_left⟩
    change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun x : M ↦ c * f x)
    exact (contMDiff_const (c := c)).mul hf.1

section HomogeneousSpace

variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
  {M : Type v} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]

def IsSmoothTransitiveAction : Prop :=
  ContMDiff (𝓘(ℝ, E d).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E n) ∞
      (fun gx : G × M ↦ gx.1 • gx.2) ∧
    ∀ x y : M, ∃ g : G, g • x = y

/-- A homogeneous abelian action is induced by a smooth homomorphism into the acting group. -/
def IsTranslationAction {k : ℕ} (ρ : E k → M → M) : Prop :=
  ∃ τ : Multiplicative (E k) →* G,
    ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E d) ∞ (fun a : E k ↦ τ (Multiplicative.ofAdd a)) ∧
    ∀ (a : E k) (x : M), ρ a x = τ (Multiplicative.ofAdd a) • x

/-- Continuity of a distribution on tests supported in each compact set. We use derivatives in
coordinates near the identity of `G` of the maps `g ↦ f (g • x)`. For a smooth transitive
action the orbit maps are submersions, so these seminorms give the usual test-function topology
on each fixed compact support. -/
def IsDistribution (T : testFunctions n M →ₗ[ℝ] ℝ) : Prop :=
  let chart := chartAt (E d) (1 : G)
  ∀ K : Set M, IsCompact K →
    ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧
      ∀ f : testFunctions n M, tsupport f.val ⊆ K →
        |T f| ≤ C * ⨆ (j : Fin (r + 1)) (x : K),
          ‖iteratedFDeriv ℝ j.val (fun z : E d ↦ f.val (chart.symm z • x.val)) (chart 1)‖

/-- The leafwise Laplacian is the sum of the squares of the infinitesimal generators of `ρ`. -/
noncomputable def leafLaplacian {k : ℕ} (ρ : E k → M → M) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin k, iteratedDeriv 2 (fun t : ℝ ↦ f (ρ (EuclideanSpace.single i t) x)) 0

/-- Test the weak equation against compactly supported smooth functions. The invariant volume
makes the leafwise Laplacian formally self-adjoint, so it acts on the test function on the
left. The test function equal to its Laplacian still has compact support. -/
def IsGloballyHypoelliptic {k : ℕ} [MeasurableSpace M] (μ : Measure M) (ρ : E k → M → M) : Prop :=
  ∀ (T : testFunctions n M →ₗ[ℝ] ℝ), IsDistribution (d := d) (G := G) T →
    ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ f →
      (∀ φ ψ : testFunctions n M, (∀ x : M, ψ.val x = leafLaplacian ρ φ.val x) →
        T ψ = ∫ x, f x * φ.val x ∂μ) →
      ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ u ∧
        ∀ φ : testFunctions n M, T φ = ∫ x, u x * φ.val x ∂μ

end HomogeneousSpace

/-- A smooth transitive action of a simply connected nilpotent Lie group with discrete
stabilizer identifies the manifold with the corresponding quotient by that stabilizer.
Writing the new action on `M` itself incorporates the smooth conjugacy by pullback. -/
def IsConjugateToNilmanifoldAction {n k : ℕ} {M : Type v}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] (ρ : E k → M → M) : Prop :=
  ∃ (d : ℕ) (N : Type) (groupN : Group N) (topN : TopologicalSpace N),
    letI := groupN
    letI := topN
    ∃ (chartN : ChartedSpace (E d) N),
      letI := chartN
      T2Space N ∧ SecondCountableTopology N ∧ LieGroup 𝓘(ℝ, E d) ∞ N ∧
      SimplyConnectedSpace N ∧
      (⊤ : Subgroup N).lowerCentralSeries k = ⊥ ∧
      ∃ (actionN : MulAction N M),
        letI := actionN
        IsSmoothTransitiveAction (d := d) (n := n) (G := N) (M := M) ∧
        IsTranslationAction (d := d) (G := N) ρ ∧
          ∃ x : M, DiscreteTopology {g : N // g • x = x}

/-- Conjecture 2 of Damjanović, Tanis and Wang. The transitive `G`-action presents `M`
as `G/D` for a closed stabilizer `D`. The finite invariant volume is normalized to one. -/
theorem main :
    ∀ (k d n : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
      [LieGroup 𝓘(ℝ, E d) ∞ G]
      (M : Type v) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
      2 ≤ k → IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
      IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
      IsTranslationAction (d := d) (G := G) ρ →
      IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
      IsConjugateToNilmanifoldAction (n := n) ρ := by
  sorry

end OMA.S_arxiv_2007_00438
