import Mathlib

/-!
# Rank and hitting distributions of a compatible Markov chain

Jeffrey Kuan, *Joint q-moments and shift invariance for the multi-species
q-TAZRP on the infinite line*, Lemma 4.6(a) and (b).
https://arxiv.org/abs/2203.06713

A chain whose nonzero transitions are exactly the covering steps gains
one rank at each time. Its hitting distribution on a fixed rank layer
is its time-n marginal, hence is a probability measure there when the
chain starts at x.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2203_06713

def history {S Ω : Type*} (Y : ℕ → Ω → S) {n : ℕ} (xs : Fin (n + 1) → S) : Set Ω :=
  {ω | ∀ i : Fin (n + 1), Y i ω = xs i}

theorem main : ∀ {S Ω : Type*} [PartialOrder S] [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → S)
    (hY : ∀ n, Measurable (Y n)) (T : S → S → ℝ≥0∞)
    (hstochastic : ∀ u, (∑' v, T u v) = 1)
    (rank : S → ℕ) (hrank : StrictMono rank)
    (hcover : ∀ u v, u ⋖ v → rank u + 1 = rank v)
    (hcompat : ∀ u v, T u v ≠ 0 ↔ u ⋖ v)
    (hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → S) (y : S),
      μ (history Y xs ∩ {ω | Y (n + 1) ω = y}) =
        μ (history Y xs) * T (xs (Fin.last n)) y),
    (∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n) ∧
    ∀ x : S, (∀ᵐ ω ∂μ, Y 0 ω = x) → ∀ n : ℕ, ∃ ν : Measure S, IsProbabilityMeasure ν ∧
      ν {y | rank y = rank x + n} = 1 ∧
      ∀ y, rank y = rank x + n → ν {y} = μ {ω | ∃ k, Y k ω = y} := by
  sorry

end OMA.S_arxiv_2203_06713
