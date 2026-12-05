import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# OEIS A274397: Positive integers `m` such that `5 ∣ σ(m)`

Source: https://oeis.org/A274397
Conjecture (M. F. Hasler, Jul 02 2016):
  `lim_{k -> oo} a(k) / k = 2` (written `lim_{n->oo} a(k)/k = 2` on OEIS, clearly denoting the
  limit as the index `k → ∞`; cf. Examples listing `a(2^k)` up to `a(2^23) = 19116191`).

Formalization notes:
* Offset 1 (`a(1) = 8, a(2) = 19, a(3) = 24, a(4) = 27, a(5) = 29, ...`).
* `ArithmeticFunction.sigma 1 m = ∑ d ∈ m.divisors, d` is the classical sum-of-divisors function
  `σ(m) = A000203(m)`.
* `isTerm m` holds iff `0 < m` and `5 ∣ σ(m)`; verified against all 71 OEIS DATA terms
  `a(1) = 8` through `a(71) = 297`.
* `a k := Nat.nth isTerm (k - 1)` is the `k`-th positive integer with `5 ∣ σ(m)` for `k ≥ 1`.
-/

namespace OMA.S_oeis_a274397

/-- Predicate defining OEIS A274397: positive integers `m` with `5 ∣ σ(m)`. -/
def isTerm (m : ℕ) : Prop :=
  0 < m ∧ 5 ∣ ArithmeticFunction.sigma 1 m

/-- OEIS A274397(k) (offset 1): the `k`-th positive integer `m` with `5 ∣ σ(m)`. -/
noncomputable def a (k : ℕ) : ℕ :=
  Nat.nth isTerm (k - 1)

/-- Conjecture (M. F. Hasler, OEIS A274397): `lim_{k → ∞} a(k) / k = 2`. -/
theorem main :
    Filter.Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ)) Filter.atTop (nhds (2 : ℝ)) := by
  sorry

end OMA.S_oeis_a274397
