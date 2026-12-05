import Mathlib

/-!
# A257744: Smallest k such that A257743(k)=n.

Source: https://oeis.org/A257744
Credit: @sobrien032

Conjecture (board text):
"If conjecture in comment in A257743 is true, then the sequence is infinite. · For example,
if this conjecture is true, then A257743 contains 10^9. Indeed, let n0 requires N>10^9 times
of the map in the name. Then there exists n1 which requires N-1 times of the map, there exists
n2 which requires N-2 times of the map,..., there exists n(N-10^9+1) which requires 10^9-1 times
of the map such that A257743(n_(N-10^9+1)) = 10^9. Therefore, a(10^9) exists."

Definitions (Vladimir Shevelev, 2015). A257743 has offset 1 (OEIS %O 1,9).
For a positive seed, strip all factors of 2 and start at the resulting odd part. Iterate
the map taking x to the odd part of 3*x+1, and stop at the first 1 or prime. The value
counts the starting odd part, so a first hit after N map applications gives value N+1.
In particular, A257743(1) = 1, and A257743(9) = 2 because the first step sends 9 to 7.
The graph assigns no value to seed 0 or to a seed without a finite first hit.

A257744 has offset 1 (OEIS %O 1,2). Its term at n is the least positive seed with
A257743 value n. Its graph has no term at indices without such a seed. In both offset lines,
the second field marks the position of the first term greater than 1.

The hypothesis is the A257743 comment in its own quantifiers: for every positive bound,
some term of A257743 exceeds it. Infinitude means that A257744 has a term at every
positive index. In the example, N counts applications and the i-th iterate from the
initial odd part has value N-i+1 through i = N-10^9+1. The example also states that
A257743 attains 10^9 and that A257744 has a term there.
-/

namespace OMA.S_oeis_a257744

/-- Divide out the largest power of 2 from a positive natural number. -/
def oddPart (n : ℕ) : ℕ := n.divMaxPow 2

/-- One application of the map on the odd trajectory. -/
def oddStep (x : ℕ) : ℕ := oddPart (3 * x + 1)

/-- A terminal value of the trajectory. -/
def stops (x : ℕ) : Prop := x = 1 ∨ x.Prime

/-- The trajectory from x first stops after exactly steps applications. -/
def firstHit (x steps : ℕ) : Prop :=
  stops ((oddStep^[steps]) x) ∧
    ∀ i < steps, ¬ stops ((oddStep^[i]) x)

/-- A257743(k) equals n. -/
def a257743 (k n : ℕ) : Prop :=
  0 < k ∧ ∃ steps : ℕ, n = steps + 1 ∧ firstHit (oddPart k) steps

/-- A257744(n) equals k. -/
def a257744 (n k : ℕ) : Prop :=
  a257743 k n ∧ ∀ j : ℕ, a257743 j n → k ≤ j

/-- The conjecture in the comment of A257743. -/
def a257743Unbounded : Prop :=
  ∀ bound : ℕ, 0 < bound → ∃ k n : ℕ, bound < n ∧ a257743 k n

/-- The conditional infinitude assertion, including the descending orbit in the example. -/
theorem main : a257743Unbounded →
    (∀ n : ℕ, 0 < n → ∃ k, a257744 n k) ∧
    (∀ k N : ℕ, 10 ^ 9 < N → a257743 k (N + 1) →
      ∀ i : ℕ, i ≤ N - 10 ^ 9 + 1 →
        a257743 ((oddStep^[i]) (oddPart k)) (N - i + 1)) ∧
    (∃ k, a257743 k (10 ^ 9)) ∧
    (∃ k, a257744 (10 ^ 9) k) := by
  sorry

end OMA.S_oeis_a257744
