import Mathlib

/-!
# A316680: The integer 1358 and its infinite continuation (when iterating the rule explained in A316650 and in the Comment section here).

Source: https://oeis.org/A316680
Credit: @sobrien032

Eric Angelini and Jean-Marc Falcoz, July 2018. OEIS revision 16 records the conjecture:

It is conjectured, when iterating the idea explained in A316650 ("Result when n is divided by the sum of its digits and the resulting integer is concatenated with the remainder"), that all integers will end either on a fixed point (the first ones are listed in A052224) or grow forever (like 907 or 1358).

For a positive integer, divide by the sum of its base-10 digits to get the integer
quotient and the nonnegative remainder. Append the ordinary decimal representation of
the remainder to the quotient, with no leading zero padding. A zero remainder appends
one zero. The step is totalized at zero by the natural-number operations in Lean.
The rule in A316650 applies to positive integers, so these are the starting values
quantified over by the conjecture.

The orbit starts at time 0. A316680 itself has offset 1,1 and starts at 1358 at
index 1, with the term at index n given by n - 1 steps for n ≥ 1. The second
offset field records that the first listed term already exceeds 1 in absolute value.

Ending on a fixed point means reaching a term that equals its own successor. A052224
lists the positive integers whose base-10 digits sum to 10, which are fixed points
because dividing by 10 and appending the units digit reconstructs the input. The
reference gives examples of fixed points. We read growing forever as tending to
infinity: for every bound, all sufficiently late terms exceed it. The starts 907
and 1358 illustrate this branch. The entry has no other conjecture.
-/

namespace OMA.S_oeis_a316680

/-- The sum of the base-10 digits of a natural number. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- One step of A316650, appending the decimal remainder to the quotient. -/
def step (n : ℕ) : ℕ :=
  let s := digitSum n
  let r := n % s
  (n / s) * 10 ^ max 1 (Nat.digits 10 r).length + r

/-- The value after k steps from n. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => step (orbit n k)

/-- A316680 at index n ≥ 1. -/
def a (n : ℕ) : ℕ := orbit 1358 (n - 1)

/-- Every positive start reaches a fixed point or tends to infinity. -/
theorem main : ∀ n : ℕ, 0 < n →
    (∃ k : ℕ, orbit n (k + 1) = orbit n k) ∨
    (∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B < orbit n k) := by
  sorry

end OMA.S_oeis_a316680
