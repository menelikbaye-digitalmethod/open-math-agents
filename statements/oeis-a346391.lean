import Mathlib

/-!
# A346391: Permutations with a cyclic product sum divisible by n²

Source: https://oeis.org/A346391
-- Credit: @julianibarz

Statement:
Conjecture: a(n) > 0 for all n > 5.

Conventions:
- The OEIS offset is 3; the first listed term is a(3).
- A permutation f of {1,...,n} is represented by the list [f(1),...,f(n)].
  All such lists are enumerated by List.permutations' of List.range' 1 n.
- We count exactly those lists with f(n) = n and f(n-1) > f(1) for which
  the sum of adjacent products, including the closing product f(n)*f(1),
  is congruent to 0 modulo n².
- List indices start at 0, so f(n-1) is at index n-2. Missing entries use
  0; this convention is irrelevant on the OEIS domain n ≥ 3.
-/

namespace OMA.S_oeis_a346391

def cyclicProductSum (p : List ℕ) : ℕ :=
  ((p.zip p.tail).map (fun xy => xy.1 * xy.2)).sum +
    p.getLast?.getD 0 * p.head?.getD 0

def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).permutations'.filter (fun p =>
    decide (p.getLast? = some n ∧
      (p[n - 2]?).getD 0 > p.head?.getD 0 ∧
      cyclicProductSum p % (n ^ 2) = 0))).length

theorem main : ∀ n : ℕ, n > 5 → a n > 0 := by
  sorry

end OMA.S_oeis_a346391
