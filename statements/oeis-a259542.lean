import Mathlib

/-!
# A259542: least unused number making the mean of neighboring terms triangular

Source: https://oeis.org/A259542
Credit: @PieLord757

Name: a(1) = 1, for n > 1 a(n) = smallest number not already in the sequence such that the
arithmetic mean of two neighboring terms is a triangular number. Offset 1.

Conjecture (in the comments): sequence is a permutation of the odd numbers.

Conventions:
* "number" means positive integer. The mean (a(n-1) + a(n)) / 2 is triangular means
  a(n-1) + a(n) = 2 * (k (k + 1) / 2) = k (k + 1) for some natural number k.
* `pre n` is the list a(1), ..., a(n + 1); the next term is the least positive m not in it with
  a(n) + m = k (k + 1) for some k (`sInf`).
* "a permutation of the odd numbers" is `Set.BijOn a (Set.Ici 1) {m | Odd m}`.
-/

namespace OMA.S_oeis_a259542

/-- The terms a(1), ..., a(n + 1). -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {m : ℕ | 0 < m ∧ m ∉ p ∧ ∃ k : ℕ, p.getLastD 0 + m = k * (k + 1)}]

/-- A259542(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (pre (n - 1)).getLastD 0

/-- The conjecture: a is a permutation of the odd numbers. -/
theorem main : Set.BijOn a (Set.Ici 1) {m : ℕ | Odd m} := by
  sorry

end OMA.S_oeis_a259542
