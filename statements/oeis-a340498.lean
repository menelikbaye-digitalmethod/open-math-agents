import Mathlib

/-!
# A340498: Where 2^n appears in A340488 for the first time.

Source: https://oeis.org/A340498
Credit: @rantech-za

The entry's comment: A subsequence of A340494 and A340497. Note that A340494 has a conjectured
g.f. So a(n) = A340494(2^n), and the conjectural content of the entry is the conjectured
generating function of A340494 (Rémy Sigrist and N. J. A. Sloane, Jan 10 2021,
https://oeis.org/A340494), read at the indices 2^n. This file states exactly that specialisation;
the full conjecture for A340494 belongs to its own entry and is not stated here.

Derivation of the formula. The conjectured g.f. of A340494 (offset 0) is
  1/(1-x) + 2x/(1-x)^2 + (1/(1-x)) * Sum_{t>=1} x^(2^t) (g(t+1)-g(t)) / (1-x^(2^t)),
where g(1), g(2), ... = 2, 3, 8, 33, 138, ... has g.f. x(2x-1)(2x^2+5x-2)/((1-x)^2(1-4x)).
Its coefficient of x^m is 1 + 2m + Sum_{t>=1} floor(m/2^t) (g(t+1)-g(t)). At m = 2^n the terms
with t > n vanish and floor(2^n/2^t) = 2^(n-t) for 1 <= t <= n, which gives
  a(n) = 1 + 2 * 2^n + Sum_{t=1}^{n} 2^(n-t) (g(t+1) - g(t)).
This formula reproduces all 21 terms of the entry's DATA (n = 0..20, from 3 to 916259689816),
and for n >= 1 it equals (10 * 4^(n-1) + 8) / 3.

Conventions.
* A340488 has offset 1. `xPrefix n` is the list of its first `n` terms, built term by term from
  the definition a(n+1) = a(n) XOR y, with y the number of m < n such that a(m) = a(n), and
  a(1) = 0; `x n` reads off the n-th term (1-indexed). These definitions are copied from the
  merged statement of A340488 (statements/oeis-a340488.lean).
* `g` is the sequence 2, 3, 8, 33, ... above, given by the linear recurrence that its rational
  g.f. determines: the denominator (1-x)^2 (1-4x) = 1 - 6x + 9x^2 - 4x^3 and the numerator has
  degree 4, so g(t) = 6 g(t-1) - 9 g(t-2) + 4 g(t-3) for t >= 5, with g(1..4) = 2, 3, 8, 33 read
  off the series; g(0) = 0 is the constant coefficient and is never used.
* The statement says that 2^n occurs in A340488, and that the index of its first occurrence is
  the formula above. That every number occurs is proved in the A340488 entry; it is part of the
  statement because a(n) is defined only through that first occurrence.
-/

namespace OMA.S_oeis_a340498

/-- The first `n` terms of A340488. -/
def xPrefix : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 =>
    let xs := xPrefix (n + 1)
    let cur := xs.getD n 0
    xs ++ [cur ^^^ (xs.take n).count cur]

/-- A340488 (1-indexed). -/
def x (n : ℕ) : ℕ := (xPrefix n).getD (n - 1) 0

/-- The sequence g = 2, 3, 8, 33, 138, ... with g.f. x(2x-1)(2x^2+5x-2)/((1-x)^2(1-4x)). -/
def g : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 8
  | 4 => 33
  | t + 5 => 6 * g (t + 4) - 9 * g (t + 3) + 4 * g (t + 2)

/-- The value of the conjectured g.f. of A340494 at index 2^n. -/
def conjecturedValue (n : ℕ) : ℤ :=
  1 + 2 * 2 ^ n + ∑ t ∈ Finset.Icc 1 n, 2 ^ (n - t) * (g (t + 1) - g t)

/-- For every `n ≥ 0`, the index where 2^n first appears in A340488 is the coefficient of
x^(2^n) in the conjectured g.f. of A340494. -/
theorem main : ∀ n : ℕ, ∃ m : ℕ, 1 ≤ m ∧ x m = 2 ^ n ∧
    (∀ k : ℕ, 1 ≤ k → k < m → x k ≠ 2 ^ n) ∧ (m : ℤ) = conjecturedValue n := by
  sorry

end OMA.S_oeis_a340498
