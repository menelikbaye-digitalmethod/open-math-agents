import Mathlib

/-!
# A367342: the numbers without comma-successors, divided by 9

Source: https://oeis.org/A367342 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry, offset 1: a(n) = n+1 for n = 1 to 8; a(n) = 100 + a(n-8) for n = 9 to 16; thereafter
a(8*i+j) = 10^(i+1) + a(8*(i-1)+j) for i >= 2, 1 <= j <= 8.
Data: 2, 3, 4, 5, 6, 7, 8, 9, 102, 103, 104, 105, 106, 107, 108, 109, 1102, 1103, ...
Comment: Conjectured to equal A367341(n)/9.

A367341 (offset 1): Numbers without comma-successors: these are the numbers k such that if the
commas sequence A121805 is started at k instead of 1, there is no second term.
Data: 18, 27, 36, 45, 54, 63, 72, 81, 918, 927, ...
A121805 (the commas sequence): a(1) = 1; for n > 1, let x be the least significant digit of
a(n-1); then a(n) = a(n-1) + x*10 + y where y is the most significant digit of a(n) and is the
smallest such y, if such a y exists. If no such y exists, stop.

Formalization notes:
* `msd m` is the most significant decimal digit of `m ≥ 1`, that is `m / 10 ^ ⌊log₁₀ m⌋`
  (`Nat.log 10 m`).
* `HasCommaSuccessor k`: some `y` with `1 ≤ y ≤ 9` is the most significant digit of
  `k + 10 * (k % 10) + y`, i.e. the commas sequence started at `k` has a second term (the most
  significant digit of a positive number lies in 1..9, and `k % 10` is the least significant
  digit of `k`).
* `A367341 n` is the `n`-th (`n ≥ 1`) positive integer without a comma-successor: `Nat.nth` of
  that set at index `n - 1`.
* `a` is A367342 by its definition. The middle clause is the case `i = 1` of the last one
  (`10^(1+1) = 100`), so for `n ≥ 9` the definition reads `a(n) = 10^((n-1)/8 + 1) + a(n-8)`,
  where `n = 8i + j` with `1 ≤ j ≤ 8` gives `i = (n-1)/8`.
* `main` states the conjecture as `9 * a(n) = A367341(n)` for every `n ≥ 1`, i.e.
  `a(n) = A367341(n)/9` exactly.
-/

namespace OMA.S_oeis_a367342

/-- The most significant decimal digit of `m ≥ 1`. -/
def msd (m : ℕ) : ℕ := m / 10 ^ Nat.log 10 m

/-- The commas sequence started at `k` has a second term. -/
def HasCommaSuccessor (k : ℕ) : Prop :=
  ∃ y : ℕ, 1 ≤ y ∧ y ≤ 9 ∧ msd (k + 10 * (k % 10) + y) = y

/-- A367341(n) for `n ≥ 1`: the `n`-th positive integer without a comma-successor. -/
noncomputable def A367341 (n : ℕ) : ℕ :=
  Nat.nth (fun k => 0 < k ∧ ¬ HasCommaSuccessor k) (n - 1)

/-- A367342(n) for `n ≥ 1`, by its definition. -/
def a (n : ℕ) : ℕ :=
  if h : n ≤ 8 then n + 1 else 10 ^ ((n - 1) / 8 + 1) + a (n - 8)
termination_by n
decreasing_by omega

/-- The conjecture: `a(n) = A367341(n) / 9`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 9 * a n = A367341 n := by
  sorry

end OMA.S_oeis_a367342
