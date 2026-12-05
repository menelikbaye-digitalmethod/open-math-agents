import Mathlib

/-!
# A319227: a(n) is the number of twin primes in the Collatz trajectory of n.

Source: https://oeis.org/A319227
Credit: @sobrien032

Conjecture (Michel Lagneau, 2018; OEIS revision 7):
"This sequence is generalizable: let a(n, p, p+2q) be the number of pairs of primes of form (p, p+2q) in the Collatz trajectory of n, q = 1, 2,... It is conjectured that a(n, p, p+2q) < =2. (see the table below)."

The trajectory starts at n, halves even terms, and replaces an odd term m by 3m + 1 until
the first 1. The Lean step fixes 1 to represent this stopping convention by iteration.
The initial term is included. The terminal 1 has no effect on the pair count.

The entry's Maple program collects distinct odd trajectory values and tests consecutive
values in increasing numerical order. Retaining this adjacency rule for the generalized
gap reproduces all the displayed two-pair configurations through n = 1071. For example,
at n = 97, the odd trajectory terms 53 and 91 intervene between the endpoints of
(47, 61) and (83, 97), respectively, excluding both pairs from the gap-14 count.
For fixed n and q, the lower prime p varies, uniquely specifying a pair; distinct pairs
may share a prime, as in the table's (41, 47) and (47, 53). Extended cardinality counts
the pairs without assuming that every Collatz trajectory reaches 1.

The OEIS offset is 1,7: the sequence starts at n = 1, and 7 is the one-based position
of the first listed term greater than 1. The generalized conjecture ranges over every
n ≥ 1 and every q ≥ 1. The entry separately conjectures a(n) ≤ 2 for the twin-prime
sequence, which is the q = 1 case. Its accompanying comment describes which two
twin-prime pairs occur when that count equals two.
-/

namespace OMA.S_oeis_a319227

/-- The Collatz update, with 1 absorbing to stop the trajectory there. -/
def collatzStep (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The set of values visited by the trajectory, including the starting value. -/
def trajectory (n : ℕ) : Set ℕ :=
  {m | ∃ k : ℕ, (collatzStep^[k]) n = m}

/-- The distinct odd values visited by the trajectory. -/
def oddTrajectory (n : ℕ) : Set ℕ :=
  {m ∈ trajectory n | m % 2 = 1}

/-- The lower primes of adjacent pairs of gap 2q in the sorted odd trajectory. -/
def pairStarts (n q : ℕ) : Set ℕ :=
  {p | p.Prime ∧ (p + 2 * q).Prime ∧
    p ∈ oddTrajectory n ∧ p + 2 * q ∈ oddTrajectory n ∧
    ∀ r ∈ oddTrajectory n, ¬ (p < r ∧ r < p + 2 * q)}

/-- The generalized count of prime pairs of gap 2q. -/
noncomputable def a (n q : ℕ) : ENat :=
  (pairStarts n q).encard

/-- The count is at most two for every positive starting value and every positive q. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, 1 ≤ q → a n q ≤ 2 := by
  sorry

end OMA.S_oeis_a319227
