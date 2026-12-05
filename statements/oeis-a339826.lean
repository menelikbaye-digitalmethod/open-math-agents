import Mathlib

/-!
# A339826: first positions of prefixes between the Fibonacci word bisections

Source: https://oeis.org/A339826

The entry conjectures that the sequence takes infinitely many distinct values. It also describes
infinite recurrence of every finite block of A339825 in A339824.

Formalization notes

* The Fibonacci word starts at index zero. Its bit at index `j` is
  `2 - floor ((j + 2) * φ) + floor ((j + 1) * φ)`, the formula in the entry's program.
  A339824 takes indices `2*j` and A339825 takes indices `2*j+1`.
* The examples, program and data use the prefix of A339824 and search for it in A339825.
  The title interchanges those two labels. Using the examples' convention and one-based search
  positions gives the listed opening terms `2, 2, 3, 7, 7, 7, 7, 7, 7, 7, 11`.
* The first conjunct establishes that each positive-length prefix has a search position.
  The last conjunct uses unbounded starting positions to express infinite occurrence.
-/

namespace OMA.S_oeis_a339826

/-- The Fibonacci word A003849, indexed from zero. -/
noncomputable def word (j : ℕ) : ℤ :=
  2 - ⌊((j : ℝ) + 2) * Real.goldenRatio⌋ + ⌊((j : ℝ) + 1) * Real.goldenRatio⌋

/-- Length-`n` blocks sampled every two bits from positions `u` and `v`. -/
def BlockEq (u v n : ℕ) : Prop :=
  ∀ i < n, word (u + 2 * i) = word (v + 2 * i)

/-- Least one-based position of the even bisection's prefix in the odd bisection. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ BlockEq 0 (2 * k - 1) n}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ BlockEq 0 (2 * k - 1) n) ∧
    (Set.range (fun n : ℕ => a (n + 1))).Infinite ∧
    (∀ s n K : ℕ, ∃ k > K, BlockEq (2 * s + 1) (2 * k) n) := by
  sorry

end OMA.S_oeis_a339826
