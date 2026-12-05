import Mathlib

/-!
# A277684: Least k such that A277109(k) = 2^n - 1.

Source: https://oeis.org/A277684
Credit: @xor2k

Comments in A277684 (the author of the entry is Dmitry Kamenetsky):
  Are the terms always increasing? Note, if the conjecture in A277109 is true then the terms in
  this sequence are guaranteed to be increasing.
  Since the conjecture in A277109 is true, this sequence is strictly increasing.
  - Hartmut F. W. Hoft, Aug 16 2018
The statement is the claim of these comments: the sequence is strictly increasing. It is stated
directly, not as an implication from the conjecture of A277109 (that conjecture, a(n) = 2^k - 1
with k > 1 implies a(n-1) = 2^(k-1) - 1 for A277109, is statement oeis-a277109).

A277109: Starting from 2^n+1, the length of the longest sequence of consecutive numbers which all
take the same number of steps to reach 1 in the Collatz (or 3x+1) problem. (Offset 0.)

Conventions:
* The Collatz map is `m ↦ m/2` (`m` even), `3m + 1` (`m` odd). `steps m` is the number of steps
  until the trajectory of `m` first reaches `1` (so `steps 1 = 0`), with values in `ℕ∞`: it is
  `⊤` if the trajectory never reaches `1`. Thus nothing about the Collatz conjecture is assumed;
  if it holds, `steps` is the usual finite step count A006577.
* `A277109(n) = L` is expressed by the predicate `RunLength n L`: `L ≥ 1`, the numbers
  `2^n + 1, ..., 2^n + L` all have the same step count, and `2^n + L + 1` has a different one
  (this is the PARI and Mathematica program of that entry; same definitions as in statement
  oeis-a277109). For each `n` at most one `L` satisfies `RunLength n L`.
* Offset 1. `a(n) = k` is expressed by the predicate `IsA n k`: `A277109(k) = 2^n - 1` and
  `A277109(j) = 2^n - 1` for no `j < k`. For each `n` at most one `k` satisfies `IsA n k`.
  Whether a(n) exists for every n (whether every 2^n - 1 occurs in A277109) is open and is
  neither assumed nor claimed.
* Strictly increasing: for all `1 ≤ m < n`, if `a(m) = k` and `a(n) = k'` then `k < k'`
  (all pairs of terms, not only consecutive ones).

Numerical check: a Python copy of the definitions gives A277109 = 1, 1, 1, 1, 1, 1, 3, 1, 3, 1, 3,
1, 1, 1, 3, 1, 3, 7, 15, 30, ... for n = 0..319 and from it a(1..17) = 0, 6, 17, 18, 69, 70, 297,
298, 299, 300, 301, 302, 303, 304, 305, 306, 307; compared with DATA: identical for the first 17
terms (DATA has 48 terms; the later ones need run lengths of 2^18 and more at indices beyond 319
and were not recomputed).
-/

namespace OMA.S_oeis_a277684

/-- The Collatz map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

open Classical in
/-- Number of steps until the trajectory of `m` first reaches `1`; `⊤` if it never does. -/
noncomputable def steps (m : ℕ) : ℕ∞ :=
  if h : ∃ i : ℕ, collatz^[i] m = 1 then (Nat.find h : ℕ∞) else ⊤

/-- `A277109(n) = L`: the run of equal step counts starting at `2^n + 1` has length exactly `L`. -/
def RunLength (n L : ℕ) : Prop :=
  1 ≤ L ∧ (∀ i : ℕ, 1 ≤ i → i ≤ L → steps (2 ^ n + i) = steps (2 ^ n + 1)) ∧
    steps (2 ^ n + L + 1) ≠ steps (2 ^ n + 1)

/-- `a(n) = k`: `k` is the least index with `A277109(k) = 2^n - 1`. -/
def IsA (n k : ℕ) : Prop :=
  RunLength k (2 ^ n - 1) ∧ ∀ j : ℕ, j < k → ¬ RunLength j (2 ^ n - 1)

/-- The sequence is strictly increasing. -/
theorem main : ∀ m n k k' : ℕ, 1 ≤ m → m < n → IsA m k → IsA n k' → k < k' := by
  sorry

end OMA.S_oeis_a277684
