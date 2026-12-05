import Mathlib

/-!
# A292692: the diagonal A258220(2n,n)

Source: https://oeis.org/A292692
-- Credit: @julianibarz

Statement:
a(n) ~ c * d^n * n! / sqrt(n).
Conjecture: d = (51*sqrt(17) - 107)/4.

Conventions:
- The offset is 0: a(0) = 1. Limits are taken as natural n tends to infinity.
- A258219(n,k) sums, over Dyck paths from (0,0) to (2n,0), the product
  of (x + k*y)/y over their peaks (x,y). The rational recurrence below
  is the evaluation given in the A258219 and A258220 source programs:
  x is the prefix length, y its final height, and t records a following down step.
- A258220(n,k) is the k-th finite difference of A258219(n,k), divided by k!;
  a(n) = A258220(2n,n). All these operations are exact rational operations.
- Asymptotic equivalence means that the ratio tends to 1. The source gives
  c = 0.28310309251343879... only numerically, so c is an unspecified positive
  real constant, not a terminating decimal. The exact conjectured d is used.
-/

namespace OMA.S_oeis_a292692

def dyckPrefix : ℕ → ℤ → Bool → ℕ → ℚ
  | 0, y, _, _ => if y = 0 then 1 else 0
  | x + 1, y, t, k =>
      if y < 0 ∨ (x + 1 : ℤ) < y then 0
      else
        dyckPrefix x (y - 1) false k *
            (if t then ((x + 1 : ℚ) + (k : ℚ) * (y : ℚ)) / (y : ℚ) else 1) +
          dyckPrefix x (y + 1) true k

def A258219 (n k : ℕ) : ℚ := dyckPrefix (2 * n) 0 false k

def A258220 (n k : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - i) *
    (Nat.choose k i : ℚ) * A258219 n i) / (Nat.factorial k : ℚ)

def a (n : ℕ) : ℚ := A258220 (2 * n) n

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) /
          (c * ((51 * Real.sqrt 17 - 107) / 4) ^ n *
            (Nat.factorial n : ℝ) / Real.sqrt (n : ℝ)))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a292692
