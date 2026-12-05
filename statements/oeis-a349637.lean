import Mathlib

/-!
# OEIS A349637: permutation of the nonsquares

Source: https://oeis.org/A349637

Credit: @max-otc

Claim: a(1) = 2 and a(n) is the smallest nonsquare positive integer not occurring earlier such that the sets of partial quotients in the periods of the continued fractions of sqrt(a(n)) and sqrt(a(n-1)) are disjoint. The conjecture is that a is a permutation of the nonsquares.
Conventions: offset 1. The periodic part of sqrt n is a_1, a_2, ..., a_r, computed by the standard (m, d, a) recurrence, and a_0 is excluded. 'Permutation' is stated as a bijection from {n ≥ 1} onto the positive nonsquares.
-/

namespace OMA.S_oeis_a349637

/-- One step of the standard (m, d, a) recurrence for the continued fraction of sqrt n. -/
def step (n : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let m' := t.2.1 * t.2.2 - t.1
  let d' := (n - m' ^ 2) / t.2.1
  (m', d', (Nat.sqrt n + m') / d')

/-- The k-th state of the recurrence; its third component is the k-th partial quotient. -/
def st (n : ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  Nat.iterate (step n) k (0, 1, Nat.sqrt n)

/-- The set of partial quotients in the periodic part of the continued fraction of sqrt n. -/
def P (n : ℕ) : Set ℕ := {x | ∃ k, 1 ≤ k ∧ (st n k).2.2 = x}

/-- The list of the first terms, built by appending the next term each time. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [2]
  | k + 1 =>
    build k ++ [sInf {m : ℕ | 0 < m ∧ ¬ IsSquare m ∧ m ∉ build k ∧
      Disjoint (P m) (P ((build k).getLastD 2))}]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).getLastD 2

/-- a is a permutation of the positive nonsquares. -/
theorem main : Set.BijOn a (Set.Ici 1) {m : ℕ | 0 < m ∧ ¬ IsSquare m} := by
  sorry

end OMA.S_oeis_a349637
