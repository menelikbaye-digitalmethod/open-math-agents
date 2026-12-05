import Mathlib

/-!
# A189665: Positions of 0's in A189664; complement of A189666.

Source: https://oeis.org/A189665
Credit: @VestigeClub

## The conjecture

OEIS A189665 (offset 1) lists the 1-indexed positions `1, 3, 4, 5, 7, 9, 10, 12, ...` of `0`
in A189664 (the fixed point of the morphism `0 -> 010`, `1 -> 001`).
Its FORMULA section states:

> 2*a(n) = A284794(n) for n>=1. (Conjectured by Clark Kimberling, see A189664).
> - _Michel Dekking_, Oct 15 2019

where A284794 is the sequence of 1-indexed positions of `-1` in A284793, the first-difference
sequence `s(i+1) - s(i)` of A284775 (the fixed point of the morphism `0 -> 01`, `1 -> 0011`).

## Definitions

* `sigma` is the morphism `0 -> 010, 1 -> 001` defining A189664; `iterA k` is its `k`-th
  iterate starting from `[0]`, and `A189664 i` (for `i >= 1`) reads the 1-indexed `i`-th letter.
* `a n` (for `n >= 1`) is the 1-indexed position of the `n`-th `0` in A189664, via `Nat.nth`
  at index `n - 1`.
* `tau` is the morphism `0 -> 01, 1 -> 0011` defining A284775; `iterB k` is its `k`-th
  iterate starting from `[0]`, and `A284775 i` (for `i >= 1`) reads the 1-indexed `i`-th letter.
* `A284793 i` (for `i >= 1`) is the first difference `(A284775 (i + 1) : ℤ) - (A284775 i : ℤ)`.
* `A284794 n` (for `n >= 1`) is the 1-indexed position of the `n`-th `-1` in A284793, via
  `Nat.nth` at index `n - 1`.
-/

namespace OMA.S_oeis_a189665

/-- The morphism `0 -> 010, 1 -> 001` generating A189664. -/
def sigma : ℕ → List ℕ
  | 0 => [0, 1, 0]
  | _ => [0, 0, 1]

/-- The `k`-th iterate of `sigma` on `[0]`. -/
def iterA (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A189664(i) for `i >= 1` (1-indexed). -/
def A189664 (i : ℕ) : ℕ := (iterA i).getD (i - 1) 0

/-- OEIS A189665(n) for `n >= 1`: 1-indexed position of the `n`-th `0` in A189664. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A189664 i = 0) (n - 1)

/-- The morphism `0 -> 01, 1 -> 0011` generating A284775. -/
def tau : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0, 0, 1, 1]

/-- The `k`-th iterate of `tau` on `[0]`. -/
def iterB (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap tau)^[k] [0]

/-- A284775(i) for `i >= 1` (1-indexed). -/
def A284775 (i : ℕ) : ℕ := (iterB i).getD (i - 1) 0

/-- A284793(i) for `i >= 1`: first differences of A284775. -/
def A284793 (i : ℕ) : ℤ := (A284775 (i + 1) : ℤ) - (A284775 i : ℤ)

/-- A284794(n) for `n >= 1`: 1-indexed position of the `n`-th `-1` in A284793. -/
noncomputable def A284794 (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A284793 i = -1) (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → 2 * a n = A284794 n := by
  sorry

end OMA.S_oeis_a189665
