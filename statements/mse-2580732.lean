import Mathlib

/-!
# Measurable manifolds in the sense of the question do not exist in positive dimension

Source: https://math.stackexchange.com/questions/2580732 (Caroline, Is there a concept of a
'measurable manifold'?, Mathematics Stack Exchange, 2017; unanswered)

> Let $(M,T)$ be a topological space. Let $\mathcal{A}=\sigma(T)$ be the $\sigma$-algebra induced
> by the topology $T$, i.e. the smallest $\sigma$-algebra that contains $T$. Then
> $(M,\mathcal{A})$ is called a measurable manifold, iff $T$ is hausdorff and second-countable
> (is this necessary?) and $\forall p \in M$ there is a open (wrt $T$) nbhd $U$, and a measurable
> bijection $\varphi:U \to \mathbb{R}^n$, where $\mathbb{R}^n$ is to be understood with
> Lebesgue-$\sigma$-algebra.
> [...]
> Would such a theory simply be to wild or boring or after all not too different from topological
> manifolds?

What is stated: the question is open-ended; we state a precise answer about the definition it
proposes, taken literally. For every `n ≥ 1`, no nonempty space is a measurable manifold of
dimension `n` in the above sense. (Reason: a second-countable space has at most continuum many
Borel sets, while `ℝⁿ` has `2 ^ 𝔠` Lebesgue measurable sets, e.g. all subsets of a null set of
cardinality `𝔠`; a bijection `φ` would pull them back injectively to Borel subsets of `U`.)
Dimension `0` is excluded because `ℝ⁰` is a point and countable discrete spaces qualify.

Conventions:
* `M` is a topological space with a measurable structure `𝒜` and `[BorelSpace M]`, i.e.
  `𝒜 = σ(T)` is the Borel σ-algebra. The neighbourhood `U` carries the restricted σ-algebra
  (Mathlib's subtype instance, the comap of `𝒜` along the inclusion).
* `ℝⁿ` is `Fin n → ℝ` with Lebesgue measure `volume`; the Lebesgue σ-algebra is the completion
  of the Borel σ-algebra, i.e. a set `s` is Lebesgue measurable iff `NullMeasurableSet s volume`.
* A measurable bijection `φ : U → ℝⁿ` means `Function.Bijective φ` and `φ ⁻¹' s` is measurable in
  `U` for every Lebesgue measurable `s` (no condition on the inverse, as in the question).
* Hausdorff is `T2Space M`, second-countable is `SecondCountableTopology M`; both are part of the
  definition, as in the question.
-/

namespace OMA.S_mse_2580732

open MeasureTheory

/-- The question's definition of a measurable manifold of dimension `n`. -/
def IsMeasurableManifold (M : Type) [TopologicalSpace M] [MeasurableSpace M] (n : ℕ) : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧
    ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ φ : U → (Fin n → ℝ), Function.Bijective φ ∧
        ∀ s : Set (Fin n → ℝ), NullMeasurableSet s volume → MeasurableSet (φ ⁻¹' s)

theorem main : ∀ (M : Type) [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    (n : ℕ), 1 ≤ n → ¬ IsMeasurableManifold M n := by
  sorry

end OMA.S_mse_2580732
