import Mathlib

/-!
# A123078: Integers that are the arithmetic mean of 1000 consecutive primes

Source: https://oeis.org/A123078
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 1) lists in increasing order the integers that are the arithmetic mean of
1000 consecutive primes: 10820, 15682, 19672, 23340, 25067, ...
(e.g. `(p(812) + p(813) + ... + p(1811))/1000 = 10820`, `p(n)` the `n`-th prime).

Conjecture (Charles R Greathouse IV, Oct 23 2012): `a(n) ~ 1000 n log n`.

Formalization notes:
* `m` is in the sequence iff `1000 m` is the sum of 1000 consecutive primes
  `Nat.nth Nat.Prime j, ..., Nat.nth Nat.Prime (j + 999)` for some `j ≥ 0`.
* `a n` is `Nat.nth` of this predicate at index `n - 1`, matching the offset 1.
* `~` is asymptotic equivalence as `n → ∞` (`Asymptotics.IsEquivalent` along `Filter.atTop`);
  `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a123078

/-- `m` is the arithmetic mean of 1000 consecutive primes. -/
def IsMean (m : ℕ) : Prop :=
  ∃ j : ℕ, 1000 * m = ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i)

/-- A123078(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsMean (n - 1)

/-- `a(n) ~ 1000 n log n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 1000 * (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a123078
