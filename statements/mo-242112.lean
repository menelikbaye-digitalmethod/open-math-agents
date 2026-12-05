import Mathlib

/-!
# How many cuts are required for a weighted-proportional cake-cutting?

Source: https://mathoverflow.net/questions/242112 (posed by Erel Segal-Halevi).
Credit: @pmcao

Setting of the source. An interval cake `[0, 1]` is to be partitioned among `n` agents. Each
agent `i` has a non-atomic value measure `V_i` on the cake and a positive integer entitlement
weight `p_i`, with total weight `Q = p_1 + ⋯ + p_n`. A partition `X_1, …, X_n` of `[0, 1]`
using at most `k` cuts is weighted-proportional if for every agent `i`,
  `V_i(X_i) / V_i(Cake) ≥ p_i / Q`.

For `n = 2`, `2` cuts always suffice, and an explicit example with weights `p_1 = n^2` and
`p_i = 1` (`i ≥ 2`) shows that at least `2n - 2` cuts may be required. The source concludes by
asking, for `n ≥ 3` agents:
  Does there always exist a weighted-proportional partition with `2n - 2` cuts?

Formalization choices. Normalizing each positive finite non-atomic measure `V_i` by `V_i([0, 1])`
yields a Borel probability measure `μ i` on `ℝ` with `NullSingletonClass (μ i)` and
`μ i (Set.Icc 0 1) = 1` (matching `statements/arxiv-1909.07141.lean`). A division of `[0, 1]`
with at most `k` cuts is specified by monotone cut coordinates `0 = c 0 ≤ c 1 ≤ ⋯ ≤ c (k + 1) = 1`
(equal consecutive points represent fewer than `k` cuts) and an owner `owner j : Fin n` for each
subinterval `[c j, c (j + 1)]`; overlaps at cut points have measure zero by `NullSingletonClass`.
-/

namespace OMA.S_mo_242112

open MeasureTheory

/-- A division of `[0, 1]` using at most `k` cuts in which each agent `i` receives a union of
subintervals of `μ i`-measure at least `(p i : ℝ) / (∑ j, p j : ℝ)`. -/
def WeightedDivisionWithCuts {n : ℕ} (μ : Fin n → Measure ℝ) (p : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ (c : Fin (k + 2) → ℝ) (owner : Fin (k + 1) → Fin n),
    Monotone c ∧ c 0 = 0 ∧ c (Fin.last (k + 1)) = 1 ∧
      ∀ i : Fin n,
        ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ))) ≤
          μ i (⋃ j ∈ {j : Fin (k + 1) | owner j = i}, Set.Icc (c j.castSucc) (c j.succ))

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∀ μ : Fin n → Measure ℝ,
        (∀ i, IsProbabilityMeasure (μ i)) →
        (∀ i, NullSingletonClass (μ i)) →
        (∀ i, μ i (Set.Icc 0 1) = 1) →
      ∀ p : Fin n → ℕ, (∀ i, 0 < p i) →
        WeightedDivisionWithCuts μ p (2 * n - 2) := by
  sorry

end OMA.S_mo_242112
