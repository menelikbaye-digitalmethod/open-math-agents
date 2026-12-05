import Mathlib

/-!
# OEIS A236243: positions of n in A235598 (Pythagorean-triple chain)

Source: https://oeis.org/A236243
Credit: Sudharsan Rajendiran

A235598 begins with a(0) = 3; for n > 0, a(n) is the smallest positive integer not yet in the
sequence which forms part of a Pythagorean triple when paired with a(n-1). A236243(k) (offset 3)
is the position of k in A235598. The entry conjectures that the terms of A236243 are a
permutation of the natural numbers.

Conventions: two positive integers `x, y` form part of a Pythagorean triple when there is `z > 0`
with `x^2 + y^2 = z^2`, `x^2 + z^2 = y^2` or `y^2 + z^2 = x^2` (either may be the hypotenuse).
A235598 is given by its defining property `IsA235598` (which determines it uniquely by strong
induction, if it exists, i.e. if the greedy construction never gets stuck). Positions are
automatically distinct, every position `n` is the position of `a(n) ≥ 3` (1 and 2 lie in no
Pythagorean triple), so the conjecture that A236243 is a permutation of the natural numbers is
equivalent to: the sequence A235598 exists as an infinite sequence and every integer `k ≥ 3`
occurs in it. This is what `main` states.
-/

namespace OMA.S_oeis_a236243

/-- `x` and `y` form part of a Pythagorean triple (as two of its three sides). -/
def PythPair (x y : ℕ) : Prop :=
  ∃ z : ℕ, 0 < z ∧ (x ^ 2 + y ^ 2 = z ^ 2 ∨ x ^ 2 + z ^ 2 = y ^ 2 ∨ y ^ 2 + z ^ 2 = x ^ 2)

/-- `a` is the sequence A235598: `a 0 = 3`, and each later term is the smallest positive integer
not among the earlier terms that forms part of a Pythagorean triple with the previous term. -/
def IsA235598 (a : ℕ → ℕ) : Prop :=
  a 0 = 3 ∧ ∀ n : ℕ,
    IsLeast {m : ℕ | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m} (a (n + 1))

/-- Conjecture: A236243 is a permutation of the natural numbers, i.e. A235598 is an infinite
sequence in which every integer `k ≥ 3` occurs (at position A236243(k)). -/
theorem main : ∃ a : ℕ → ℕ, IsA235598 a ∧ ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, a n = k := by
  sorry

end OMA.S_oeis_a236243
