import Mathlib

/-!
# A259260: least unused number making the mean of neighboring terms a square

Source: https://oeis.org/A259260
Credit: @PieLord757

Name: With a(1) = 1, a(n) is the smallest number not already in the sequence such that the
arithmetic mean of two neighboring terms is a square. Offset 1.

Conjecture (in the comments): Conjectured to be a permutation of the odd numbers.

Conventions:
* "number" means positive integer. The mean (a(n-1) + a(n)) / 2 is a square means
  a(n-1) + a(n) = 2 s^2 for some natural number s.
* `pre n` is the list a(1), ..., a(n + 1); the next term is the least positive m not in it with
  a(n) + m twice a square (`sInf`).
* "a permutation of the odd numbers" is `Set.BijOn a (Set.Ici 1) {m | Odd m}`: a restricted to the
  indices n ≥ 1 is a bijection onto the odd natural numbers.
-/

namespace OMA.S_oeis_a259260

/-- The terms a(1), ..., a(n + 1). -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {m : ℕ | 0 < m ∧ m ∉ p ∧ ∃ s : ℕ, p.getLastD 0 + m = 2 * s ^ 2}]

/-- A259260(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (pre (n - 1)).getLastD 0

/-- The conjecture: a is a permutation of the odd numbers. -/
theorem main : Set.BijOn a (Set.Ici 1) {m : ℕ | Odd m} := by
  sorry

end OMA.S_oeis_a259260
