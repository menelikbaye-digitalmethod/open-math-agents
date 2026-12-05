import Mathlib

/-!
# Lifting invariant sets and attracting blocks along an (approximate) semiconjugacy

Source: https://arxiv.org/abs/2609.01509, Theorem 1.1 and Theorem 1.4 with Definition 1.2
(Patrick Bailon, Marcio Gameiro, Brittany Gelb, William Kalies, Miroslav Kramar,
Konstantin Mischaikow, Bernardo Rivas, Ewerton Vieira, "Characterizing High-dimensional
Dynamics by Combinatorial-Topological Methods on a Latent Space")

Let `X` and `Z` be compact metric spaces and let `f : X → X`, `g : Z → Z`, `E : X → Z` be
continuous.

* Theorem 1.1. If `E` is surjective and `E ∘ f = g ∘ E` (a semiconjugacy), then the image
  under `E` of every invariant set of `f` is an invariant set of `g`, and every invariant
  set of `g` is the image under `E` of some invariant set of `f`. Here a set `S` is
  invariant for `f` when `f(S) = S`.
* Theorem 1.4. If `N` is an attracting block for `g` and the residual of `g ∘ E` against
  `E ∘ f` over the preimage of `N` is strictly below the tolerance of `N`, then the
  preimage of `N` under `E` is an attracting block for `f`. No semiconjugacy and no
  surjectivity is assumed here.

Modelling notes. An attracting block (Definition 1.2) is a compact set mapped into its own
interior. The tolerance of `N` is the supremum of all `ν > 0` such that the open
`ν`-neighbourhood of the image of `N` is contained in `N`; it is taken in `[0, ∞]`, so that
it is `∞` when every `ν` works (for instance when `N` is the whole space) and `0` when no
`ν` works. The residual is the supremum of the distances `d(g(E x), E(f x))` over `x` in
the preimage of `N`, also taken in `[0, ∞]` (so it is `0` when the preimage is empty, in
which case the conclusion holds trivially). The paper's remarks on lifting the Conley index,
which it leaves open, are not part of this statement.
-/

namespace OMA.S_arxiv_2609_01509

open scoped ENNReal

universe u v

/-- Definition 1.2: a compact set `N` is an attracting block for `f` if `f` maps `N` into
the interior of `N`. -/
def IsAttractingBlock {X : Type u} [TopologicalSpace X] (f : X → X) (N : Set X) : Prop :=
  IsCompact N ∧ f '' N ⊆ interior N

/-- Definition 1.2: the tolerance of `N` with respect to `f`, the supremum in `[0, ∞]` of
the `ν > 0` for which the open `ν`-neighbourhood of `f(N)` is contained in `N`. -/
noncomputable def tolerance {X : Type u} [PseudoMetricSpace X] (f : X → X) (N : Set X) :
    ℝ≥0∞ :=
  ⨆ (ν : ℝ) (_ : 0 < ν) (_ : Metric.thickening ν (f '' N) ⊆ N), ENNReal.ofReal ν

/-- The residual of `g ∘ E` against `E ∘ f` over the preimage of `N` under `E`, the left
side of inequality (4) of the paper, as a supremum in `[0, ∞]`. -/
noncomputable def residual {X : Type u} {Z : Type v} [PseudoMetricSpace Z]
    (f : X → X) (g : Z → Z) (E : X → Z) (N : Set Z) : ℝ≥0∞ :=
  ⨆ x ∈ E ⁻¹' N, edist (g (E x)) (E (f x))

/-- Theorem 1.1 (invariant sets correspond under a semiconjugacy) and Theorem 1.4
(attracting blocks lift under a residual bound below the tolerance). -/
theorem main :
    (∀ (X : Type u) (Z : Type v) [MetricSpace X] [CompactSpace X] [MetricSpace Z]
        [CompactSpace Z] (f : X → X) (g : Z → Z) (E : X → Z),
        Continuous f → Continuous g → Continuous E → Function.Surjective E →
        (∀ x, E (f x) = g (E x)) →
        (∀ S : Set X, f '' S = S → g '' (E '' S) = E '' S) ∧
        (∀ S : Set Z, g '' S = S → ∃ T : Set X, f '' T = T ∧ E '' T = S)) ∧
    (∀ (X : Type u) (Z : Type v) [MetricSpace X] [CompactSpace X] [MetricSpace Z]
        [CompactSpace Z] (f : X → X) (g : Z → Z) (E : X → Z) (N : Set Z),
        Continuous f → Continuous g → Continuous E →
        IsAttractingBlock g N → residual f g E N < tolerance g N →
        IsAttractingBlock f (E ⁻¹' N)) := by
  sorry

end OMA.S_arxiv_2609_01509
