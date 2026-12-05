import Mathlib

/-!
# A347793: Intersection of Beatty sequences for 2^(1/3) and 2^(2/3)

Source: https://oeis.org/A347793
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The Beatty sequence of `r` is `floor(k r)`, `k = 0, 1, 2, ...`:
for `2^(1/3)` it starts 0, 1, 2, 3, 5, 6, 7, 8, 10, 11, ... and for `2^(2/3)` it starts
0, 1, 3, 4, 6, 7, 9, 11, 12, ... . The sequence A347793 (offset 0) lists the numbers that are
in both, in increasing order: 0, 1, 3, 6, 7, 11, 12, 15, 17, 20, ...

Let `d(n) = a(n) - 2n`. Conjecture (OEIS comment): `(d(n))` is unbounded below and above, and
`d(n) = 0` for infinitely many `n`.

Formalization notes:
* `a n` is `Nat.nth` of the membership predicate of the intersection, so `a 0 = 0` is its least
  element, in agreement with the offset 0 of the OEIS entry.
* `d` takes integer values (`a(n) - 2n` can be negative).
-/

namespace OMA.S_oeis_a347793

/-- Membership in the Beatty sequence `floor(k r)`, `k ≥ 0`. -/
def InBeatty (r : ℝ) (m : ℕ) : Prop :=
  ∃ k : ℕ, m = ⌊(k : ℝ) * r⌋₊

/-- A347793(n): the `n`-th (from 0) common term of the Beatty sequences of `2^(1/3)`, `2^(2/3)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth
    (fun m : ℕ => InBeatty ((2 : ℝ) ^ ((1 : ℝ) / 3)) m ∧ InBeatty ((2 : ℝ) ^ ((2 : ℝ) / 3)) m) n

/-- `d(n) = a(n) - 2n`. -/
noncomputable def d (n : ℕ) : ℤ :=
  (a n : ℤ) - 2 * (n : ℤ)

/-- `d` is unbounded below and above, and vanishes infinitely often. -/
theorem main :
    (∀ B : ℤ, ∃ n : ℕ, d n < B) ∧ (∀ B : ℤ, ∃ n : ℕ, B < d n) ∧ {n : ℕ | d n = 0}.Infinite := by
  sorry

end OMA.S_oeis_a347793
