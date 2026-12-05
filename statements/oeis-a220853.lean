import Mathlib

/-!
# A220853: Denominators of the fraction (30*n+7) * binomial(2*n,n)^2 * 2F1([1/2 - n/2, -n/2], [1], 64)/(-256)^n, where 2F1 is the hypergeometric function.

Source: https://oeis.org/A220853
Credit: @xor2k

Alexander R. Povolotsky (Feb 27 2013), in the formula section of A220853:
  Conjectures:
  a(n) = (A061549(n))^2.
  a(n) = 4^A120738(n).
  a(n) = 4^(log_2(16^n/((n/2) + (1/2) + (Sum_{k=0..n} (-(-1)^(binomial(n,k)))/2)))).
All three conjectures of the block are stated, as one conjunction, for every n ≥ 0 (offset 0).

Conventions:
* 2F1 is Mathlib's `ordinaryHypergeometric` over ℝ, the sum over m ≥ 0 of
  (a)_m (b)_m / ((c)_m m!) x^m. Here one of the two upper parameters 1/2 - n/2, -n/2 is a
  nonpositive integer, so the series terminates and its value at x = 64 is the finite sum (the
  polynomial value that the Maple and Mathematica programs of the entry compute); the lower
  parameter is 1, so no division by zero occurs.
* `frac n` is the real number (30 n + 7) binomial(2n,n)^2 2F1(1/2 - n/2, -n/2; 1; 64) / (-256)^n.
  It is rational; `a n` is the denominator (in lowest terms, positive) of the rational number equal
  to it (`a n` would be 0 if `frac n` were irrational; the theorem excludes this, the right sides
  being positive).
* A061549 is defined by its own name: denominator of the probability that there is no error when
  the average of 2n numbers is computed, assuming errors of +1, -1 are possible and each occurs
  with p = 1/4. Reading: the 2n errors are independent, each is +1 with probability 1/4, -1 with
  probability 1/4 and 0 with probability 1/2; the average has no error iff the errors sum to 0.
  An error pattern is e : Fin (2n) → Fin 3 with error (e i) - 1; `prob n` is the total probability
  of the patterns with error sum 0 and `A061549 n` its denominator in lowest terms.
* A000120 n (`wt n`) is the number of 1's in the binary expansion of n, and A120738 is defined by
  its name, A120738(n) = 4*n - A000120(n) (natural subtraction; A000120(n) ≤ n, nothing is
  truncated).
* The third conjecture is stated in ℝ: log_2 is `Real.logb 2`, the outer power is the real power
  with base 4, and the sum has the summand (-(-1)^binomial(n,k))/2 for k = 0..n.

Numerical check: a Python copy of the definitions (exact rational arithmetic, terminating 2F1 sum)
gives for a(0..19)
  1, 64, 16384, 1048576, 1073741824, 68719476736, 17592186044416, 1125899906842624,
  4611686018427387904, 295147905179352825856, 75557863725914323419136,
  4835703278458516698824704, 4951760157141521099596496896, 316912650057057350374175801344,
  81129638414606681695789005144064, 5192296858534827628530496329220096,
  85070591730234615865843651857942052864, 5444517870735015415413993718908291383296,
  1393796574908163946345982392040522594123776, 89202980794122492566142873090593446023921664;
compared with DATA: identical for the first 14 terms (all the terms of the entry). The literal
definition of A061549 gives 1, 8, 128, 1024, 32768 for n = 0..4, the DATA of A061549, and
4*n - wt n gives 0, 3, 7, 10, 15, 18, 22, 25, 31, 34, the DATA of A120738. All three conjectures
were checked for n < 60.
-/

namespace OMA.S_oeis_a220853

/-- A000120: the number of 1's in the binary expansion of n. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- A120738 (offset 0): a(n) = 4*n - A000120(n). -/
def A120738 (n : ℕ) : ℕ := 4 * n - wt n

/-- The probability that 2n independent errors, each +1 with probability 1/4, -1 with probability
1/4 and 0 with probability 1/2, sum to 0. The pattern e has the errors (e i) - 1. -/
def prob (n : ℕ) : ℚ :=
  ∑ e : Fin (2 * n) → Fin 3,
    if ∑ i, (((e i : ℕ) : ℤ) - 1) = 0 then ∏ i, (if e i = 1 then (1 / 2 : ℚ) else 1 / 4) else 0

/-- A061549 (offset 0): the denominator of that probability. -/
def A061549 (n : ℕ) : ℕ := (prob n).den

/-- The fraction of the title, as a real number. -/
noncomputable def frac (n : ℕ) : ℝ :=
  (30 * (n : ℝ) + 7) * ((Nat.choose (2 * n) n : ℕ) : ℝ) ^ 2 *
    ordinaryHypergeometric (1 / 2 - (n : ℝ) / 2) (-(n : ℝ) / 2) (1 : ℝ) (64 : ℝ) / (-256 : ℝ) ^ n

open Classical in
/-- A220853 (offset 0): the denominator of the rational number `frac n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ q : ℚ, (q : ℝ) = frac n then (Classical.choose h).den else 0

/-- Povolotsky's three conjectures. -/
theorem main : ∀ n : ℕ,
    a n = A061549 n ^ 2 ∧
    a n = 4 ^ A120738 n ∧
    (a n : ℝ) = (4 : ℝ) ^ Real.logb 2 ((16 : ℝ) ^ n /
      ((n : ℝ) / 2 + 1 / 2 + ∑ k ∈ Finset.range (n + 1), (-(-1 : ℝ) ^ Nat.choose n k) / 2)) := by
  sorry

end OMA.S_oeis_a220853
