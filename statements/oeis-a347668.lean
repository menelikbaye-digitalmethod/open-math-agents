import Mathlib

/-!
# OEIS A347668: Indices of records in A347409

Source: https://oeis.org/A347668
Credit: Sudharsan Rajendiran

A347409(n) is the longest run of halving steps in the trajectory from `n` to 1 in the Collatz
(3x+1) map, or -1 if no such trajectory exists. A347668 lists the indices of records in A347409,
`1, 2, 3, 15, 21, 75, 151, ...` (offset 1). Chai Wah Wu conjectured (Sep 29 2021):
1. A347409(a(n)) is even for `n ≥ 11`;
2. all even numbers `> 2` appear as A347409(a(n)) for some `n`.

Conventions: `collatz m` is `m / 2` for even `m` and `3m + 1` for odd `m`. If some iterate of
`n` equals 1, the trajectory is followed for exactly `Nat.find` (first hitting time of 1) steps by
the fuelled function `run`, which tracks the current run of consecutive halvings and the best run;
otherwise the value is -1. A record index is `m ≥ 1` whose value exceeds the values at all
`1 ≤ j < m`; `a n = Nat.nth IsRecord (n - 1)` (offset 1). Conjecture 2 is stated as: every even
`e > 2` is the A347409-value of some record index (equivalently of some `a(n)`).
-/

namespace OMA.S_oeis_a347668

/-- The Collatz map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- Follow the trajectory for `fuel` steps from `m`, with `cur` the current run of halvings and
`best` the longest run so far; returns the longest run. -/
def run : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, cur, best => max best cur
  | f + 1, m, cur, best =>
    if m ≤ 1 then max best cur
    else if m % 2 = 0 then run f (m / 2) (cur + 1) best
    else run f (3 * m + 1) 0 (max best cur)

open Classical in
/-- A347409(n): longest run of halving steps in the Collatz trajectory from `n` to 1, or -1. -/
noncomputable def L (n : ℕ) : ℤ :=
  if h : ∃ k, collatz^[k] n = 1 then (run (Nat.find h) n 0 0 : ℤ) else -1

/-- `m ≥ 1` is an index of a record of A347409. -/
def IsRecord (m : ℕ) : Prop := 1 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → j < m → L j < L m

/-- A347668(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main :
    (∀ n : ℕ, 11 ≤ n → Even (L (a n))) ∧
    (∀ e : ℕ, Even e → 2 < e → ∃ n : ℕ, 1 ≤ n ∧ L (a n) = e) := by
  sorry

end OMA.S_oeis_a347668
