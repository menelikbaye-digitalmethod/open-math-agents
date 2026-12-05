import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# OEIS A339744: Numbers `k` such that `rad(k)^2 < σ(k)`

Source: https://oeis.org/A339744
Conjecture (OEIS A339744):
  "The percentage of terms decreases as 10^k increases, and a plausible conjecture is that the
  asymptotic density of this sequence is 0."

Formalization notes:
* Offset 1 (`4, 8, 9, 16, 18, 24, 25, 27, 32, 36, 48, 49, 54, ...`).
* `rad k := ∏ p ∈ k.primeFactors, p` is the squarefree kernel (radical) of `k` (OEIS A007947).
* `ArithmeticFunction.sigma 1 k = ∑ d ∈ k.divisors, d` is the sum-of-divisors function (OEIS A000203).
* `isTerm k` holds iff `0 < k` and `rad k ^ 2 < σ(k)`; verified against all 30 OEIS DATA terms
  `4, 8, 9, ..., 192`.
* Asymptotic density `0` is formalized as `#{k ∈ [1, N] : isTerm k} / N → 0` as `N → ∞`.
-/

namespace OMA.S_oeis_a339744

/-- The squarefree kernel (radical) of `k` (OEIS A007947): the product of distinct prime factors of `k`. -/
def rad (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p

/-- Predicate defining OEIS A339744: positive integers `k` satisfying `rad(k)^2 < σ(k)`. -/
def isTerm (k : ℕ) : Prop :=
  0 < k ∧ rad k ^ 2 < ArithmeticFunction.sigma 1 k

instance instDecidablePredIsTerm : DecidablePred isTerm := fun k => by
  unfold isTerm
  infer_instance

/-- Conjecture (OEIS A339744): the asymptotic density of `{k > 0 : rad(k)^2 < σ(k)}` is `0`. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter isTerm).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  sorry

end OMA.S_oeis_a339744
