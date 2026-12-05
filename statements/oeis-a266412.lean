import Mathlib

/-!
# A266412: Inverse permutation to A266411.

Source: https://oeis.org/A266412
Credit: @xor2k

Ruud H.G. van Tol (Apr 03 2026), in the formula section of A266412 (see A004001):
  Conjecture: a(2^(k-1)+1) = 2^k, for k > 0.

Conventions:
* `g` is A004001 (Hofstadter-Conway $10000 sequence), `g 1 = g 2 = 1`,
  `g n = g (g (n-1)) + g (n - g (n-1))`, padding `g 0 = 0`. For well-founded recursion the
  two inner indices are clamped, `min (g (n-1)) (n-1)` and `n - max (g (n-1)) 1`; the clamps
  never act, since `1 <= g m <= m` for `m >= 1` (proved in the solution).
* `c n = 2 * g n - n` is A004074 (offset 1), in ℕ; the subtraction is never truncated
  (`2 g(n) >= n`, proved in the solution).
* A266411: a(1) = 1, after which a(n) is the (A004074(n)+1)-th positive integer (in increasing
  order) not among a(1), ..., a(n-1). `used n` is the finset {a(1), ..., a(n)}; the
  (c+1)-th element of a set of naturals is `Nat.nth p c` (0-indexed). Padding `A266411 0 = 0`.
* A266412 is the inverse permutation: `a m` is the least `n >= 1` with `A266411 n = m`
  (`sInf`, which would be 0 if `m` were never attained).

Numerical check: a Python copy of these definitions gives
  A004001: 1, 1, 2, 2, 3, 4, 4, 4, 5, 6, 7, 7, 8, 8, 8, 8, 9, 10, 11, 12, ...
  A004074: 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 3, 2, 3, 2, 1, 0, 1, 2, 3, 4, ...
  A266411: 1, 2, 4, 3, 6, 8, 7, 5, 10, 12, 14, 13, 16, 15, 11, 9, 18, 20, 22, 24, ...
  A266412: 1, 2, 4, 3, 8, 5, 7, 6, 16, 9, 15, 10, 12, 11, 14, 13, 32, 17, 31, 18, ...
compared with DATA: identical for all 75, 96, 86, 84 terms of the respective entries.
The conjecture was checked numerically for k <= 14.
-/

namespace OMA.S_oeis_a266412

/-- A004001, the Hofstadter-Conway $10000 sequence (clamped indices, see header). -/
def g : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => g (min (g (n + 2)) (n + 2)) + g (n + 3 - max (g (n + 2)) 1)
decreasing_by all_goals omega

/-- A004074: `2 * A004001(n) - n`. -/
def c (n : ℕ) : ℕ := 2 * g n - n

/-- The term chosen at step `n` when the finset `U` of earlier terms is already used. -/
noncomputable def pick (n : ℕ) (U : Finset ℕ) : ℕ :=
  if n = 1 then 1 else Nat.nth (fun m => 0 < m ∧ m ∉ U) (c n)

/-- `used n` is the finset of the first `n` terms of A266411. -/
noncomputable def used : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (pick (n + 1) (used n)) (used n)

/-- A266411 (offset 1). -/
noncomputable def A266411 (n : ℕ) : ℕ := if n = 0 then 0 else pick n (used (n - 1))

/-- A266412 (offset 1), the inverse permutation of A266411. -/
noncomputable def a (m : ℕ) : ℕ := sInf {n : ℕ | 0 < n ∧ A266411 n = m}

/-- van Tol's conjecture: a(2^(k-1)+1) = 2^k for k > 0. -/
theorem main : ∀ k : ℕ, 0 < k → a (2 ^ (k - 1) + 1) = 2 ^ k := by
  sorry

end OMA.S_oeis_a266412
