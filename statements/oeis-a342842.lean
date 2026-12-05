import Mathlib

/-!
# OEIS A342842

[Source](https://oeis.org/A342842). The iteration map is
[OEIS A342369](https://oeis.org/A342369).

For positive integers `p` and `k`, retain the pair `(p, k)` if the `k`-th iterate
starting at `6*p - 2` has value `3*m + 2` for a positive integer `m`.
Put the retained pairs in increasing lexicographic order, comparing `p` first.
The conjecture is that the resulting values of `m) form a permutation of the
positive integers.
-/

namespace OMA.S_oeis_a342842

/-- The reverse Collatz map used by A342842. -/
def step (n : ℕ) : ℕ :=
  if n % 3 = 2 then (2 * n - 1) / 3 else 2 * n

/-- The iterate attached to a pair of positive parameters. -/
def iterateAt (w : ℕ × ℕ) : ℕ := step^[w.2] (6 * w.1 - 2)

/-- The pair contributes one value to the sequence. -/
def IsHit (w : ℕ × ℕ) : Prop :=
  0 < w.1 ∧ 0 < w.2 ∧ ∃ m : ℕ, 0 < m ∧ iterateAt w = 3 * m + 2

theorem main :
    ∃ hits : ℕ → ℕ × ℕ,
      (∀ w : ℕ × ℕ, IsHit w ↔ ∃ i : ℕ, hits i = w) ∧
      (∀ i j : ℕ, i < j →
        (hits i).1 < (hits j).1 ∨ ((hits i).1 = (hits j).1 ∧ (hits i).2 < (hits j).2)) ∧
      Function.Bijective (fun i : ℕ => (iterateAt (hits i) - 2) / 3 - 1) := by
  sorry

end OMA.S_oeis_a342842
