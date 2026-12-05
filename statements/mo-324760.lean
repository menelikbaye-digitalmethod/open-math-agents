import Mathlib

/-!
# Integration over a Surface without using Partition of Unity

Source: https://mathoverflow.net/questions/324760 (Wakabaloola, 6 March 2019)
Credit: @sobrien032

Question (MathOverflow 324760, Wakabaloola, 6 March 2019). Given a compact Riemann surface `M`,
an open cover `U = {U_1, U_2, ...}` of `M` by holomorphic charts `(U_m, φ_m)` with coordinates
`z_m = φ_m(p)` and holomorphic transition functions `z_m = f_{mn}(z_n)`, and a globally defined
top form `ω = ω(z, z̄) dz ∧ dz̄`, suppose we construct non-overlapping sets `{V_1, V_2, ...}`
(with `V_m ⊆ U_m` covering `M` up to measure zero).
"My question is whether I can compute `I` via a sum of integrals over the `{V_1, V_2, ...}`
(to guarantee no overcounting) without using a partition of unity; i.e., is it true that:
`I = ∑_m ∫_{V_m} ω = ∑_m ∫_{V_m} ω_m(z_m, z̄_m) dz_m ∧ dz̄_m` (*)"
Update I also asks for the equality with a partition of unity `{λ_m}` subordinate to `U`:
`I = ∫_M ω = ∫_M ω (∑_m λ_m) = ∑_m ∫_{U_m} ω λ_m = ∑_m ∫_{V_m} ω`.

`main` states the affirmative answer.

Definitions and conventions:
* A compact Riemann surface is a compact Hausdorff 1-dimensional complex manifold:
  `[TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]`.
  (Connectedness is not required for the identity, so we do not impose `[ConnectedSpace M]`.
  Over `ℂ` on open sets, complex-analyticity `ω`, `C^∞` smoothness `∞`, and complex
  differentiability `1` are all equivalent to holomorphicity.)
* The open cover by holomorphic charts `{(U_m, φ_m)}` is modeled as a countable family
  `φ : ι → OpenPartialHomeomorph M ℂ` (`[Countable ι]`, covering both finite covers and
  countably infinite covers `{U_1, U_2, ...}`) of charts in the maximal holomorphic atlas
  `(contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M` with `⋃ m, (φ m).source = Set.univ`.
  The transition functions `φ m ∘ (φ n).symm` are automatically holomorphic and satisfy the
  cocycle relations on overlaps.
* `TopForm M` formalizes a globally defined smooth complex-valued top form (`(1, 1)`-form)
  `η = η_e(z, z̄) dz ∧ dz̄` on `M`: for every holomorphic chart `e` in the maximal atlas,
  `η.coeff e : ℂ → ℂ` is real-smooth (`ContDiffOn ℝ ∞`) on `e.target`, and on chart overlaps
  `z ∈ (e₁.symm.trans e₂).source` it satisfies the pullback law
  `η.coeff e₁ z = η.coeff e₂ (e₂ (e₁.symm z)) * ‖deriv (e₂ ∘ e₁.symm) z‖ ^ 2`,
  corresponding to `dz₂ ∧ dz̄₂ = |f'_{21}(z₁)|² dz₁ ∧ dz̄₁`.
* Since `dz ∧ dz̄ = (dx + i dy) ∧ (dx - i dy) = -2i dx ∧ dy` and Mathlib's `volume` on `ℂ` is
  standard 2D Lebesgue measure `dx dy`, `chartIntegral φ η S` is
  `(-2 * Complex.I) * ∫ z in φ '' S, η.coeff φ z`, and `weightedChartIntegral ψ f η` is
  `(-2 * Complex.I) * ∫ z in ψ.target, (f (ψ.symm z) : ℂ) * η.coeff ψ z`.
* `partitionIntegral ψ ρ η` defines the standard manifold integral `I = ∫_M η` via a smooth
  partition of unity `ρ : SmoothPartitionOfUnity κ 𝓘(ℝ, ℂ) M Set.univ` subordinate to an open
  cover by holomorphic charts `ψ` (`∑ᶠ k, weightedChartIntegral (ψ k) (ρ k) η`, a finite sum by
  compactness of `M`). Quantifying universally over all `(ψ, ρ)` simultaneously captures the
  intrinsic manifold integral `I = ∫_M η` in (*) and Update I's equality (the special case `ψ = φ`).
* The illustrative figure of non-overlapping sets `{V_1, V_2, ...}` is formalized by the standard
  measure-theoretic conditions: `V m ⊆ (φ m).source`, each `φ m '' V m` is Lebesgue measurable
  (`NullMeasurableSet (φ m '' V m) volume`), pairwise overlaps have measure zero
  (`Pairwise fun m n => volume (φ m '' (V m ∩ V n)) = 0`, covering both strictly disjoint pieces
  and regions meeting along boundaries of measure zero), and the uncovered set has measure zero
  in every chart (`∀ m, volume (φ m '' ((φ m).source \ ⋃ n, V n)) = 0`).
* Using `HasSum` asserts both convergence of `∑_m ∫_{V_m} η` (for possibly countably infinite `ι`,
  reducing to a finite sum when `ι` is finite) and equality with `partitionIntegral ψ ρ η`.
* What was not stated: the question's illustrative examples (curvature form and volume form) are
  instances of `TopForm M`; Update I's prose question ("how might one derive the last equality")
  is a request for a proof rather than an additional mathematical claim; Update II notes an
  external Math.SE answer.
-/

namespace OMA.S_mo_324760

open scoped Manifold ContDiff
open MeasureTheory

/-- A globally defined smooth complex-valued top form `η = η(z, z̄) dz ∧ dz̄` on a Riemann surface
`M`, specified by its real-smooth (`C^∞`) coordinate coefficient `coeff e` on every holomorphic
chart `e` in the maximal atlas, obeying the `(1, 1)`-form transformation law under holomorphic
coordinate changes. -/
structure TopForm (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] where
  coeff : OpenPartialHomeomorph M ℂ → ℂ → ℂ
  contDiffOn : ∀ e ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M,
    ContDiffOn ℝ ∞ (coeff e) e.target
  transform : ∀ e₁ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M,
    ∀ e₂ ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M,
    ∀ z ∈ (e₁.symm.trans e₂).source,
      coeff e₁ z = coeff e₂ (e₂ (e₁.symm z)) * ((‖deriv (e₂ ∘ e₁.symm) z‖ ^ 2 : ℝ) : ℂ)

/-- The integral `∫_S η_φ(z, z̄) dz ∧ dz̄` of a top form `η` over a subset `S ⊆ φ.source`
computed in the holomorphic chart `φ`, using `dz ∧ dz̄ = -2i dx ∧ dy`. -/
noncomputable def chartIntegral {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] (φ : OpenPartialHomeomorph M ℂ) (η : TopForm M)
    (S : Set M) : ℂ :=
  (-2 * Complex.I) * ∫ z in φ '' S, η.coeff φ z

/-- The integral `∫_{φ.source} f · η` of a real-weighted top form in the holomorphic chart `φ`. -/
noncomputable def weightedChartIntegral {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] (φ : OpenPartialHomeomorph M ℂ) (f : M → ℝ)
    (η : TopForm M) : ℂ :=
  (-2 * Complex.I) * ∫ z in φ.target, (f (φ.symm z) : ℂ) * η.coeff φ z

/-- The manifold integral `I = ∫_M η` computed via a smooth partition of unity `ρ` subordinate to
a family of holomorphic charts `ψ`. -/
noncomputable def partitionIntegral {M κ : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] (ψ : κ → OpenPartialHomeomorph M ℂ)
    (ρ : SmoothPartitionOfUnity κ 𝓘(ℝ, ℂ) M Set.univ) (η : TopForm M) : ℂ :=
  ∑ᶠ k, weightedChartIntegral (ψ k) (ρ k) η

/-- On a compact Riemann surface `M`, the integral of a globally defined smooth top form `η`
(defined via any smooth partition of unity subordinate to holomorphic charts) equals the sum of
its local chart integrals over any countable family of Lebesgue measurable sets `V m ⊆ (φ m).source`
that are pairwise non-overlapping up to measure zero and cover `M` up to measure zero. -/
theorem main :
    ∀ {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] [Countable ι]
      (φ : ι → OpenPartialHomeomorph M ℂ)
      (ψ : κ → OpenPartialHomeomorph M ℂ)
      (ρ : SmoothPartitionOfUnity κ 𝓘(ℝ, ℂ) M Set.univ)
      (η : TopForm M)
      (V : ι → Set M),
      (∀ m, φ m ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M) →
      (⋃ m, (φ m).source) = Set.univ →
      (∀ k, ψ k ∈ (contDiffGroupoid ω 𝓘(ℂ)).maximalAtlas M) →
      (ρ.IsSubordinate fun k => (ψ k).source) →
      (∀ m, V m ⊆ (φ m).source) →
      (∀ m, NullMeasurableSet (φ m '' V m) volume) →
      (Pairwise fun m n => volume (φ m '' (V m ∩ V n)) = 0) →
      (∀ m, volume (φ m '' ((φ m).source \ ⋃ n, V n)) = 0) →
      HasSum (fun m => chartIntegral (φ m) η (V m))
        (partitionIntegral ψ ρ η) := by
  sorry

end OMA.S_mo_324760
