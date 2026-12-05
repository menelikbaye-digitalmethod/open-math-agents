import Mathlib

/-!
# A354538: a(n) is the least k such that A322523(k) = n.

Source: https://oeis.org/A354538
Credit: @xor2k

A322523: a(n) is the least nonnegative integer k for which there does not exist i < j with i+j=n and
a(i)=a(j)=k (offset 1; 0, 0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, ...). Comment of A354538: 'Given a series of boxes
(starting at 0), put each positive integer, in sequence, in the first box in which it is not the sum of two
different numbers already in that box. The sequence is the smallest number in each box.' So the n-th box is the
set of positive integers k with A322523(k) = n.

Conjecture (formula section of A354538, by the author of the entry; Jianing Song, Oct 17 2022, adds
'For the correctness and the formula and the conjecture see A322523'):
  For n >= 0, the contents of the n-th box are (conjecture):
  1) All the positive integers == b(i) mod 3^(n+1) where 1 <= i <= 2^n and {b(i)} is some strictly increasing
     sequence of 2^n integers such that b(1)=a(n), b(2^n)= 5*3^(n-1).
  2) The additional 'misfit' entry 2*3^n.

Conventions:
* `A322523` (offset 1) is defined from its own name by recursion on n: the least k such that no i < j with
  1 ≤ i, i + j = n has A322523 i = A322523 j = k. The value at 0 is not a term and is never used (i ≥ 1).
* `a` is A354538 (offset 0), defined from its own name: the least k ≥ 1 with A322523 k = n (not by the closed
  form (3^n + 7)/2 of the entry).
* The conjecture is stated for every n ≥ 0 as: there is b : ℕ → ℕ, strictly increasing on 1..2^n, with
  b(1) = a(n), such that a positive integer k is in box n exactly if k ≡ b(i) mod 3^(n+1) for some
  1 ≤ i ≤ 2^n, or k = 2*3^n.
* Edge slip of the entry: the clause b(2^n) = 5*3^(n-1) is degenerate at n = 0 (there 2^n = 1, b(1) = a(0) = 1,
  while 5*3^(-1) is not an integer), so this clause is stated for n ≥ 1 only; all other clauses are stated for
  n = 0 as well (box 0 is the numbers ≡ 1 mod 3 together with the misfit 2).
* The formula a(n) = (3^n + 7)/2 for n ≥ 2 in the same section is a separate, non-conjectural line and is not
  part of this statement.

Numerical check: a Python copy of the two definitions gives A322523 = 0, 0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1,
2, 0, 3, 2, 0, 3, ... (compared with DATA: identical for the first 40 terms) and a = 1, 3, 8, 17, 44, 125, 368,
1097, 3284 (compared with DATA: identical for the first 9 terms, computed from the greedy sequence up to
3^8 + 50). The conjecture as stated here was checked for n = 0..6 on that range; the residues are
{1}, {3, 5}, {8, 9, 11, 15}, {17, 20, 24, 26, 27, 29, 33, 45}, ...
-/

namespace OMA.S_oeis_a354538

/-- A322523 (offset 1): `A322523 n` is the least `k` for which there do not exist `i < j` with `i + j = n`
and `A322523 i = A322523 j = k` (indices are positive). -/
noncomputable def A322523 : ℕ → ℕ
  | n => sInf {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (A322523 i = k ∧ A322523 j = k)}
decreasing_by all_goals omega

/-- A354538 (offset 0): the least `k ≥ 1` with `A322523 k = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ A322523 k = n}

/-- The conjectured contents of the n-th box `{k ≥ 1 | A322523 k = n}`. -/
theorem main : ∀ n : ℕ, ∃ b : ℕ → ℕ,
    (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 2 ^ n → b i < b j) ∧
    b 1 = a n ∧
    (1 ≤ n → b (2 ^ n) = 5 * 3 ^ (n - 1)) ∧
    ∀ k : ℕ, 1 ≤ k →
      (A322523 k = n ↔ (∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ n ∧ k ≡ b i [MOD 3 ^ (n + 1)]) ∨ k = 2 * 3 ^ n) := by
  sorry

end OMA.S_oeis_a354538
