import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# OEIS A200982: Numbers `k` with `∑_{j=1}^{k-1} j^(λ(k)/2) ≡ 0 (mod k)`

Source: https://oeis.org/A200982
Conjecture (OEIS A200982):
  "The asymptotic density is zero."

Formalization notes:
* Offset 1 (`1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 28, ...`).
* `carmichaelLambda k := Monoid.exponent (ZMod k)ˣ` is Carmichael's reduced totient function
  `λ(k)` (OEIS A002322), the exponent of the multiplicative group `(ℤ/kℤ)ˣ`.
* For every `k ≥ 3`, `λ(k)` is even, so `carmichaelLambda k / 2` is the exact quotient `λ(k)/2`.
  For `k = 1`, the sum over `Finset.Ico 1 1` is `0` (`1 ∣ 0`, matching `a(1) = 1`); for `k = 2`,
  `λ(2) / 2 = 0` and the sum over `Finset.Ico 1 2` is `1` (`¬ 2 ∣ 1`, matching `2 ∉ A200982`).
  Verified against all 62 OEIS DATA terms `1, 3, 5, ..., 133`.
* Asymptotic density `0` is formalized as `count N / N → 0` as `N → ∞`, where
  `count N = #{k ∈ [1, N] : isTerm k}`.
-/

namespace OMA.S_oeis_a200982

/-- Carmichael's reduced totient function `λ(k)` (OEIS A002322), the exponent of `(ℤ/kℤ)ˣ`. -/
noncomputable def carmichaelLambda (k : ℕ) : ℕ :=
  Monoid.exponent (ZMod k)ˣ

/-- Predicate defining OEIS A200982: positive integers `k` satisfying
`∑_{j=1}^{k-1} j^(λ(k)/2) ≡ 0 (mod k)`. -/
def isTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ k ∣ ∑ j ∈ Finset.Ico 1 k, j ^ (carmichaelLambda k / 2)

open scoped Classical in
/-- Counting function `#{k ∈ [1, N] : isTerm k}` for OEIS A200982. -/
noncomputable def count (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter isTerm).card

/-- Conjecture (OEIS A200982): the asymptotic density of OEIS A200982 is `0`. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => (count N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  sorry

end OMA.S_oeis_a200982
