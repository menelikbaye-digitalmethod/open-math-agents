import Mathlib

/-!
# A268630: a(n)^2 + a(n+1) prime, lexicographically earliest without duplicates

Source: https://oeis.org/A268630
Credit: @PieLord757

Name: a(n)^2 + a(n+1) is prime; lexicographically earliest sequence of nonnegative integers with
this property and containing no duplicates. Offset 0.

Conjecture (in the comments): Conjectured to be a permutation of the nonnegative integers.

Conventions:
* The lexicographically earliest such sequence is built greedily: a(0) = 0 and a(n+1) is the least
  unused m with a(n)^2 + m prime. A choice always exists (infinitely many primes exceed a(n)^2 and
  all but finitely many m are unused), so greedy choices never get stuck, and the greedy sequence
  is the lexicographically earliest one (this reproduces the data).
* "a permutation of the nonnegative integers" is `Function.Bijective a`.
-/

namespace OMA.S_oeis_a268630

/-- The terms a(0), ..., a(n). -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {m : ℕ | m ∉ p ∧ (p.getLastD 0 ^ 2 + m).Prime}]

/-- A268630(n). -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

/-- The conjecture: a is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a268630
