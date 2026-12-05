import Mathlib

/-!
# A097267: Least diagonal with a specified number of primitive quadruples

Source: https://oeis.org/A097267
-- Credit: @julianibarz

Statement:
Conjecture: a(15)=a(38)=0.

Conventions:
- OEIS offset is 0,2: the sequence starts at n = 0, with a(0) = 1.
- A quadruple has positive integer legs x ≤ y ≤ z, diagonal d, and
  x² + y² + z² = d², with gcd(x,y,z,d) = 1. Permutations are counted once;
  equal legs are allowed. This follows the counting program in A097266,
  the counting sequence linked by the source.
- a(n) is the least positive diagonal with exactly n such quadruples,
  or zero when none exists. The infimum of an empty set of naturals is zero.
- Every positive diagonal is eligible; the definition imposes no parity
  restriction and does not replace the sequence by its conjectured values.
-/

namespace OMA.S_oeis_a097267

def primitiveQuadrupleCount (d : ℕ) : ℕ :=
  ((Finset.Icc 1 (d - 1)).sum fun z =>
    (Finset.Icc 1 z).sum fun y =>
      ((Finset.Icc 1 y).filter fun x =>
        x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 ∧
          Nat.gcd (Nat.gcd (Nat.gcd x y) z) d = 1).card)

noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ primitiveQuadrupleCount d = n}

theorem main : a 15 = 0 ∧ a 38 = 0 := by
  sorry

end OMA.S_oeis_a097267
