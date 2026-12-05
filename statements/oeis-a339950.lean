import Mathlib

/-!
# OEIS A339950: k-sections of the Fibonacci word with just two run-lengths

Source: https://oeis.org/A339950
Credit: Sudharsan Rajendiran

A339950 lists the numbers `k` such that all `k`-sections of the infinite Fibonacci word
`W = A014675` have just two different run-lengths. Don Reble conjectured (Apr 2021) that
`a(n) = A189378(n-1) + 1` for `n ≥ 2`, where `A189378(m) = m + ⌊m r/s⌋ + ⌊m t/s⌋` with
`r = 2`, `s = (-1 + √5)/2`, `t = (1 + √5)/2`.

Conventions: `W(n) = ⌊(n+2)φ⌋ - ⌊(n+1)φ⌋` for `n ≥ 0` (formula of A014675, offset 0), and the
`k`-sections are `(W(k i + j))_{i ≥ 0}` for `j = 0, ..., k-1`. Following the Mathematica program
that produced the data (maximum run length over all sections equals 2), `k` qualifies iff no
section has a run of length at least 3, i.e. there is no `n` with
`W(n) = W(n+k) = W(n+2k)`, and some section has a run of length 2, i.e. `W(n) = W(n+k)` for
some `n`; then the run-lengths are exactly 1 and 2 (sections of this aperiodic word are not
periodic). `a(n)` is the `n`-th such `k` (offset 1), via `Nat.nth` (0-indexed).
-/

namespace OMA.S_oeis_a339950

/-- A014675: the infinite Fibonacci word over `{1, 2}` (offset 0). -/
noncomputable def W (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 2) * Real.goldenRatio⌋ - ⌊((n : ℝ) + 1) * Real.goldenRatio⌋

/-- All `k`-sections of `W` have run-lengths exactly 1 and 2. -/
def Good (k : ℕ) : Prop :=
  0 < k ∧ (∀ n, ¬ (W n = W (n + k) ∧ W (n + k) = W (n + 2 * k))) ∧ ∃ n, W n = W (n + k)

/-- A339950(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Good (n - 1)

/-- A189378(m) = m + ⌊m r/s⌋ + ⌊m t/s⌋ with r = 2, s = (-1+√5)/2, t = (1+√5)/2. -/
noncomputable def b (m : ℕ) : ℤ :=
  (m : ℤ) + ⌊(m : ℝ) * 2 / ((-1 + Real.sqrt 5) / 2)⌋ +
    ⌊(m : ℝ) * ((1 + Real.sqrt 5) / 2) / ((-1 + Real.sqrt 5) / 2)⌋

theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = b (n - 1) + 1 := by
  sorry

end OMA.S_oeis_a339950
