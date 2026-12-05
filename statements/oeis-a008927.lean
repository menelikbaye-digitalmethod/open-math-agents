import Mathlib

/-!
# A008927: Star addition chains with maximal element n

Source: https://oeis.org/A008927
-- Credit: @julianibarz

Statement:
Conjecture: a(n) ~ 2^n/n. — Martin Fuller, Apr 29 2025.

Conventions:
- OEIS offset is 1 (the offset field is 1,4). Chains begin at 1, are strictly
  increasing, and end at n. All lengths are counted, including the singleton
  chain for n = 1, rather than only chains of minimal length.
- For each term after the first, that term is the immediately preceding term
  plus some earlier term; the immediately preceding term itself is allowed.
- A chain is represented in descending order as a sublist of n,...,2,1,
  with first entry n. Each such sublist is generated exactly once.
  The resulting count at n = 0 is 0, an extension outside the OEIS domain.
- The symbol ~ means asymptotic equivalence as n tends to infinity through
  natural numbers. Both sides are real valued, so division is real division.
-/

namespace OMA.S_oeis_a008927

/-- The input lists a chain from its greatest entry down to its first entry. -/
def isStarChain : List ℕ → Bool
  | [] => false
  | [x] => x == 1
  | x :: y :: xs =>
      ((y :: xs).any fun z => x == y + z) && isStarChain (y :: xs)

/-- Number of all increasing star addition chains from 1 to n. -/
def a (n : ℕ) : ℕ :=
  (((List.range' 1 n).reverse.sublists).filter fun l =>
    (l.head? == some n) && isStarChain l).length

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a008927
