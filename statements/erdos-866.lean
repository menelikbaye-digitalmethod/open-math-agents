import Mathlib

/-!
# Erdős Problem 866

Source: https://www.erdosproblems.com/866
Credit: @pcwebbjr

A problem of Choi, Erdős and Szemerédi. Let `k ≥ 3` and let `g_k(N)` be minimal such that if
`A ⊆ {1, …, 2N}` has `|A| ≥ N + g_k(N)`, then there exist integers `b_1, …, b_k` such that all
`binom(k, 2)` pairwise sums `b_i + b_j` (`i < j`) lie in `A` (the `b_i` themselves need not be in
`A`). Estimate `g_k(N)`.

Known results recorded on the source page: Choi, Erdős and Szemerédi proved `g_3(N) = 2`,
`g_4(N) ≪ 1`, `g_5(N) ≍ log N`, `g_6(N) ≍ N^{1/2}`, in general `g_k(N) ≪_k N^{1 - 2^{-k}}`, and,
for every `ε > 0`, `g_k(N) > N^{1 - ε}` once `k` is sufficiently large. van Doorn showed
`g_4(N) ≤ 2032`. The odd numbers in `{1, …, 2N}` show `g_k(N) ≥ 0`.

Formalization notes:

* `main` states the estimate as it is currently known (the conjunction of the results above).
  The source question is open-ended; this is the estimate of `g_k` the literature gives, in the
  style of other open-ended Erdős statements in this collection.
* The `b_i` are required to be pairwise distinct (`Function.Injective b`). The source does not say
  so explicitly, but without it the problem degenerates: any `A ⊆ {1, …, 2N}` with `N + 1`
  elements contains an even number `2x`, and `b_1 = ⋯ = b_k = x` would put every pairwise sum in
  `A`, giving `g_k(N) ≤ 1` and contradicting the recorded result `g_3(N) = 2`.
* The `b_i` are positive integers. The source says only integers, but that reading makes the
  recorded `g_3(N) = 2` false: three distinct elements of `A` with even total are the pairwise
  sums of three distinct integers, and any `A ⊆ {1, …, 2N}` with `|A| ≥ N + 1`, `N ≥ 3`, has such
  a triple, so `g_3(N) ≤ 1`. A brute force over all `A ⊆ {1, …, 2N}` gives `g_3(N) = 2` for
  `N ≥ 4` exactly when the `b_i` are distinct and positive (`g_3 = 2, 3, 3, 2, 2, …`), which is
  also why `g_3(N) = 2` is stated only for large `N`. (Pointed out in review by ThomasRbr.)
* `g k N` is the least `g : ℕ` for which the implication holds. The set of such `g` is never
  empty: for `g = N + 1` no `A ⊆ {1, …, 2N}` has `N + g` elements, so the implication holds
  vacuously. Hence `sInf` is a genuine minimum, not a junk value.
* `g_3(N) = 2` is stated for all sufficiently large `N` (`∀ᶠ N in atTop`), and the bound for
  `g_4` as a uniform constant. `≍` is `Asymptotics.IsTheta atTop`, `≪` is
  `Asymptotics.IsBigO atTop`, both as functions of `N : ℕ` with real values; `log` is the
  natural logarithm (the base does not matter up to constants).
* The last conjunct reads: for every `ε > 0` there is `K` such that for every `k ≥ K`,
  `g_k(N) > N^{1 - ε}` for all sufficiently large `N`.
-/

namespace OMA.S_erdos_866

open Filter

/-- `A` contains all pairwise sums `b_i + b_j` (`i < j`) of some `k` distinct positive integers. -/
def HasPairwiseSums (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ b : Fin k → ℕ, Function.Injective b ∧ (∀ i, 0 < b i) ∧
    ∀ i j : Fin k, i < j → b i + b j ∈ A

/-- Every `A ⊆ {1, …, 2N}` with `|A| ≥ N + g` contains the pairwise sums of `k` distinct
positive integers. -/
def IsThreshold (k N g : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 * N) → N + g ≤ A.card → HasPairwiseSums k A

/-- `g_k(N)`: the least `g` with `IsThreshold k N g`. -/
noncomputable def g (k N : ℕ) : ℕ :=
  sInf {m : ℕ | IsThreshold k N m}

/-- Erdős Problem 866, the known estimates of `g_k(N)` (Choi, Erdős, Szemerédi). -/
theorem main :
    (∀ᶠ N : ℕ in atTop, g 3 N = 2) ∧
    (∃ C : ℕ, ∀ N : ℕ, g 4 N ≤ C) ∧
    Asymptotics.IsTheta atTop (fun N : ℕ => (g 5 N : ℝ)) (fun N : ℕ => Real.log N) ∧
    Asymptotics.IsTheta atTop (fun N : ℕ => (g 6 N : ℝ)) (fun N : ℕ => Real.sqrt N) ∧
    (∀ k : ℕ, 3 ≤ k →
      Asymptotics.IsBigO atTop (fun N : ℕ => (g k N : ℝ))
        (fun N : ℕ => (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) < (g k N : ℝ)) := by
  sorry

end OMA.S_erdos_866
