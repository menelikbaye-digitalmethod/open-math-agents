import Mathlib

/-!
# OEIS A126892: row of Wythoff's array containing the sums T(n,j-1) + T(n,j+1)

Source: https://oeis.org/A126892
Credit: Sudharsan Rajendiran

A126892(n) (offset 0) is the row of Wythoff's array `T` containing the sequence of values
`T(n,j-1) + T(n,j+1)`. Conjecture (in the entry, edited by Dean Hickerson, Feb 2007), with `H` the
Hofstadter G-sequence A005206: if the Zeckendorf representation of `n` ends in 1, then
`a(n) = 15 + 29 H(n-H(n)) + 18 (n - H(n) - H(n-H(n)))`; otherwise `a(n) = 1 + 7 H(H(n)) + 4 (H(n) - H(H(n)))`,
unless the Zeckendorf representation of `n` has one of the endings `10100, 101000100, 1010001000100, ...`,
in which case `a(n) = a(n+1) - 11`.

Conventions.
* Wythoff's array with rows and columns from 0, as in the entry's program:
  `T(i,j) = i F(j+1) + F(j+2) floor((i+1) φ)` with `F = Nat.fib` and `φ` the golden ratio.
* `a(n)` is the least row `v` such that two consecutive sums `T(n,j) + T(n,j+2)` and
  `T(n,j+1) + T(n,j+3)` (i.e. the entry's `T(n,j-1) + T(n,j+1)` for consecutive `j ≥ 1`) are two
  consecutive entries `T(v,k), T(v,k+1)` of row `v`. Since every positive integer occurs exactly once in the
  array, this row is unique, and then the whole tail of the sums lies in it.
* Zeckendorf representations are `Nat.zeckendorf n` (the list of indices `i ≥ 2` with `n = ∑ F(i)`), so
  the binary digit `b(i)` of the entry is `i ∈ Nat.zeckendorf n`; ending in 1 means `2 ∈ Nat.zeckendorf n`.
* The endings: the `k`-th ending (`k ≥ 1`), obtained from `10100` by `k - 1` times replacing the left-hand 1
  with `10100`, has its 1s exactly at the indices `4, 8, ..., 4k` and `4k + 2`, and has length `4k + 1`
  (indices `2, ..., 4k + 2`). The representation of `n` ends in it when, for every `i < 4k + 3`,
  `i ∈ Nat.zeckendorf n` iff `i` is one of those indices.
* `H` is given as any function with `H(0) = 0` and `H(n+1) = n + 1 - H(H(n))` (this determines A005206).
-/

namespace OMA.S_oeis_a126892

/-- Wythoff's array `T(i,j) = i F(j+1) + F(j+2) floor((i+1) φ)`, rows and columns from 0. -/
noncomputable def T (i j : ℕ) : ℕ :=
  i * Nat.fib (j + 1) + Nat.fib (j + 2) * ⌊((i + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊

/-- A126892(n): the least row `v` of Wythoff's array such that two consecutive values of the sums
`T(n,j) + T(n,j+2)` are two consecutive entries of row `v`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ j k : ℕ, T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)}

/-- The Zeckendorf representation of `n` ends in the `k`-th ending `10100`, `101000100`, ...:
its 1s at indices below `4k + 3` are exactly at `4, 8, ..., 4k` and `4k + 2`. -/
def EndsIn (n k : ℕ) : Prop :=
  ∀ i : ℕ, i < 4 * k + 3 →
    (i ∈ Nat.zeckendorf n ↔ ((∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ i = 4 * t) ∨ i = 4 * k + 2))

theorem main :
    ∀ H : ℕ → ℕ, H 0 = 0 → (∀ n : ℕ, H (n + 1) = n + 1 - H (H n)) →
      ∀ n : ℕ,
        (2 ∈ Nat.zeckendorf n →
          a n = 15 + H (n - H n) * 29 + (n - H n - H (n - H n)) * 18) ∧
        (2 ∉ Nat.zeckendorf n → (∃ k : ℕ, 1 ≤ k ∧ EndsIn n k) → a n = a (n + 1) - 11) ∧
        (2 ∉ Nat.zeckendorf n → ¬ (∃ k : ℕ, 1 ≤ k ∧ EndsIn n k) →
          a n = 1 + H (H n) * 7 + (H n - H (H n)) * 4) := by
  sorry

end OMA.S_oeis_a126892
