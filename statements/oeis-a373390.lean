import Mathlib

/-!
# A373390: conjectures (C1) and (C4) of A373790 about the primes in A373390

Source: https://oeis.org/A373390 and https://oeis.org/A373790

Credit: @jsnider3

A373390: a(n) = n for n <= 3; for n > 3, a(n) is the smallest unused positive number that is
coprime to a(n-1) but has a common factor with at least one of a(1), ..., a(n-2).
Data: `1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, ...`.
The entry proves that the sequence is a permutation of the positive integers (N. J. A. Sloane,
Jun 19 2024) and says: A373790 has several as-yet unproved conjectures related to this sequence.
A373790 lists four of them. This file states two:

* (C1): for each prime p > 3, exactly one multiple of p appears in A373390 before p itself.
* (C4): the primes appear in their natural order; furthermore, if k*p is the first multiple of p
  that appears and m*q is the first multiple of q that appears, with p < q primes, then k*p
  appears before m*q.

Conjectures (C2) (the multiple that introduces p is 2p or 3p) and (C3) (it occurs exactly two
terms before p, except for p = 7) are not stated here.

`a n` follows the OEIS indexing (`n >= 1`); `a 0 = 0` is a dummy value outside the sequence.
For `n > 3`, `a n` is the least positive `x` different from `a 1, ..., a (n - 1)`, coprime to
`a (n - 1)`, with `gcd x (a i) > 1` for some `1 <= i <= n - 2`. A direct simulation of this
definition reproduces the 76 terms of the OEIS data.

In (C1), every index `j >= 1` with `a j = p` has exactly one index `i` with `1 <= i < j` and
`p ∣ a i` (the sequence is injective, so there is only one such `j`). In (C4) the second part is
stated as: every multiple of `q` in the sequence is preceded by some multiple of `p`, which says
that the first multiple of `p` comes before the first multiple of `q`.
-/

namespace OMA.S_oeis_a373390

/-- `a 1 = 1`, `a 2 = 2`, `a 3 = 3`; for `n > 3`, the least positive integer not among
`a 1, ..., a (n - 1)` that is coprime to `a (n - 1)` and has a common factor with one of
`a 1, ..., a (n - 2)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 3 then n
  else sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
      Nat.Coprime x (a (n - 1)) ∧
      ∃ i : Fin n, 0 < (i : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ 1 < Nat.gcd x (a i)}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- Conjectures (C1) and (C4) of A373790. -/
theorem main :
    (∀ p : ℕ, p.Prime → 3 < p →
      (∃ j, 0 < j ∧ a j = p) ∧
      ∀ j, 0 < j → a j = p → ∃! i, 0 < i ∧ i < j ∧ p ∣ a i) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ i j, 0 < i → 0 < j → a i = p → a j = q → i < j) ∧
      ∀ j, 0 < j → q ∣ a j → ∃ i, 0 < i ∧ i < j ∧ p ∣ a i) := by
  sorry

end OMA.S_oeis_a373390
