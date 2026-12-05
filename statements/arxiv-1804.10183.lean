import Mathlib

/-!
# Last weak ladder time of a random walk

Igor Kortchemski and Loïc Richier,
*Condensation in critical Cauchy Bienaymé–Galton–Watson trees*, Lemma 11, equation (9).
https://arxiv.org/abs/1804.10183

A weak ladder time occurs when the walk is at least as high as at every earlier time,
equivalently when all nonempty suffix sums of its increments so far are nonnegative.
It is the last such time through n exactly when the subsequent partial sums through n
are strictly negative. The lemma factors the probability and identifies the weak
ladder probability with survival above or at zero.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace OMA.S_arxiv_1804_10183

def prefixSum {m : ℕ} (a : Fin m → ℤ) (k : Fin m) : ℤ :=
  ∑ i : Fin (k.val + 1), a ⟨i.val, by omega⟩

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (x : ℕ → Ω → ℤ),
    (∀ i, Measurable (x i)) → iIndepFun x μ → (∀ i, IdentDistrib (x i) (x 0) μ μ) →
    ∀ j n : ℕ, j ≤ n →
    let record := {ω : Ω | ∀ k : Fin j,
      0 ≤ prefixSum (fun i : Fin j => x i.rev.val ω) k}
    let survives := {ω : Ω | ∀ k : Fin j,
      0 ≤ prefixSum (fun i : Fin j => x i.val ω) k}
    let firstLadderAfter := {ω : Ω | ∀ k : Fin (n - j),
      prefixSum (fun i : Fin (n - j) => x i.val ω) k < 0}
    let lastLadder := record ∩ {ω : Ω | ∀ k : Fin (n - j),
      prefixSum (fun i : Fin (n - j) => x (j + i.val) ω) k < 0}
    μ lastLadder = μ record * μ firstLadderAfter ∧
      μ record * μ firstLadderAfter = μ survives * μ firstLadderAfter := by
  sorry

end OMA.S_arxiv_1804_10183
