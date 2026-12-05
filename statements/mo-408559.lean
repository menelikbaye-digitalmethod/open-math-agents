import Mathlib

/-!
# Submersion and fiber bundle

Source: https://mathoverflow.net/questions/408559
Credit: @thomasfredrickson

Question (piper1967): Ehresmann's theorem says proper surjective submersions are fiber bundles.
Is there an example of a differentiable map that is a submersion between differentiable
manifolds `f : M → N` such that all level sets are diffeomorphic but `f` is not a fiber bundle?

Known context: in the comments Jason Starr says yes (algebraic examples, with links) and
Moishe Kohan points to surjective entire functions without critical points.

Formalization notes:
* Differentiable manifolds are smooth (`C^∞`) manifolds without boundary, Hausdorff and second
  countable, modelled on a finite-dimensional real normed space (`IsManifold 𝓘(ℝ, E) ∞ M`).
  The example `f` is required to be smooth.
* Submersion: the tangent map `mfderiv f x` is surjective at every point `x`.
* Level sets `f ⁻¹' {a}` of a submersion are closed embedded submanifolds; two of them are
  diffeomorphic iff there are mutually inverse bijections between them which are smooth as maps
  defined on these subsets of `M` (`ContMDiffOn`). This is `AreDiffeomorphic`.
* Fiber bundle (smooth, as in the differentiable category): every point of `N` lies in the base
  set of a local trivialization `f ⁻¹' U ≃ U × F` (Mathlib's `Bundle.Trivialization F f`), with `F`
  a smooth manifold, which is a diffeomorphism. This is `IsSmoothFiberBundle`.
-/

namespace OMA.S_mo_408559

open scoped ContDiff Manifold

/-- Two subsets of a manifold are diffeomorphic: mutually inverse bijections between them, both
smooth on their domains. -/
def AreDiffeomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (A B : Set M) : Prop :=
  ∃ φ ψ : M → M, Set.MapsTo φ A B ∧ Set.MapsTo ψ B A ∧ Set.LeftInvOn ψ φ A ∧
    Set.LeftInvOn φ ψ B ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ A ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ B

/-- `f : M → N` is a smooth fiber bundle: every point of `N` has a smooth local trivialization
of `f`, with typical fiber a smooth manifold `F`. -/
def IsSmoothFiberBundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {N : Type} [TopologicalSpace N] [ChartedSpace E' N] (f : M → N) : Prop :=
  ∀ b : N, ∃ (EF : Type) (_ : NormedAddCommGroup EF) (_ : NormedSpace ℝ EF)
    (_ : FiniteDimensional ℝ EF) (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace EF F)
    (_ : IsManifold 𝓘(ℝ, EF) ∞ F) (e : Bundle.Trivialization F f), b ∈ e.baseSet ∧
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E').prod 𝓘(ℝ, EF)) ∞ e e.source ∧
      ContMDiffOn (𝓘(ℝ, E').prod 𝓘(ℝ, EF)) 𝓘(ℝ, E) ∞ e.toOpenPartialHomeomorph.symm e.target

theorem main : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
    (_ : IsManifold 𝓘(ℝ, E) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (E' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
    (_ : FiniteDimensional ℝ E') (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E' N)
    (_ : IsManifold 𝓘(ℝ, E') ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (f : M → N),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f ∧
    (∀ x : M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) ∧
    (∀ a b : N, AreDiffeomorphic (E := E) (f ⁻¹' {a}) (f ⁻¹' {b})) ∧
    ¬ IsSmoothFiberBundle (E := E) (E' := E') f := by
  sorry

end OMA.S_mo_408559
