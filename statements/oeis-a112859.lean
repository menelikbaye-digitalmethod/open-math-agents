import Mathlib

/-!
# A112859: primes such that the sum of the predecessor and successor primes is divisible by 29

Source: https://oeis.org/A112859
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A112859 (offset 1) lists the primes such that the sum of the predecessor and successor primes
is divisible by 29: 149, 433, 463, 491, 839, 907, 929, 953, 1217, ... For instance 149 is a
term because `139 + 151 = 290 = 29 * 10`.

Conjecture (Charles R Greathouse IV, Apr 08 2025; a consequence of the Hardy-Littlewood
k-tuple conjecture): `a(n) ~ 28*n log n`.

Formalization notes:
* `Nat.nth Nat.Prime i` is the prime of index `i` counted from 0, so a prime with a
  predecessor is `Nat.nth Nat.Prime i` with `i >= 1`, and its neighbours have indices
  `i - 1` and `i + 1`.
* `a n` for `n >= 1` is `Nat.nth` of the membership predicate at index `n - 1`.
-/

namespace OMA.S_oeis_a112859

/-- `p` is a prime whose neighbouring primes have a sum divisible by 29. -/
def InSeq (p : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ p = Nat.nth Nat.Prime i ∧
    29 ∣ Nat.nth Nat.Prime (i - 1) + Nat.nth Nat.Prime (i + 1)

/-- A112859(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth InSeq (n - 1)

/-- `a(n) ~ 28 n log n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 28 * (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a112859
