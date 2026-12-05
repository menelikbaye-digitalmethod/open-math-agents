import Mathlib.Init

/-!
# A221834. Compositions with a single occurrence of 1 frozen

Source: https://oeis.org/A221834 (Gregory L. Simay's conjecture).
The entry defines a(m) as the coefficient of x^m in the sum, over k ≥ 1,
of x^k (1 + x + … + x^(k-1))^(k-1). Its comment calls the count for
compositions of 5 the term 13. That term is the coefficient of x^6,
so we compare compositions of n with the coefficient of x^(n+1),
using the convention shown by the worked example.

If there is precisely one part equal to 1, its position is ignored:
we take the representative with that part last, preserving the order
of all other parts. Otherwise the composition retains its full order.
This reproduces the comment's thirteen representatives for n=5.
-/

namespace OMA.S_oeis_a221834

/-- Coefficient of x^d in (1 + x + … + x^(k-1))^slots. -/
def boxCoeff (k : Nat) : Nat → Nat → Nat
  | 0, d => if d = 0 then 1 else 0
  | slots + 1, d => ((List.range k).map fun j =>
      if j ≤ d then boxCoeff k slots (d - j) else 0).sum

def a (m : Nat) : Nat :=
  ((List.range m).map fun j => boxCoeff (j + 1) j (m - (j + 1))).sum

/-- All ordered lists of positive parts summing to n. To add one unit,
either prepend a new part 1 or increase the existing first part. -/
def compositions : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (compositions n).flatMap fun parts =>
      match parts with
      | [] => [[1]]
      | p :: ps => [1 :: p :: ps, (p + 1) :: ps]

def frozenCount (n : Nat) : Nat :=
  ((compositions n).filter fun parts =>
    parts.count 1 != 1 || parts.getLast? == some 1).length

theorem main : ∀ n : Nat, 1 ≤ n → a (n + 1) = frozenCount n := by
  sorry

end OMA.S_oeis_a221834
