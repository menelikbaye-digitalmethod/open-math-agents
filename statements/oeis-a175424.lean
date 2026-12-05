import Mathlib

/-!
# A175424: Iteration steps of left-associated decimal digit power towers to a single digit

Source: https://oeis.org/A175424
-- Credit: @julianibarz

Statement:
Conjecture: max(a(n)) = 4.

Conventions:
- Offset 0: `a n` is defined for all `n : ℕ`.
- For `r` with base-10 digits `D_1, ..., D_k` from most to least significant, one iteration step
  (A175420) evaluates `(((D_k ^ D_(k-1)) ^ D_(k-2)) ^ ...) ^ D_1`. Since `Nat.digits 10 r` lists
  digits least-significant first (`[D_k, D_(k-1), ..., D_1]`, and `[]` for `r = 0`), `step r` is
  `0` when `r = 0` and `ds.foldl (· ^ ·) d` when `Nat.digits 10 r = d :: ds`.
- `a n` is the least `k : ℕ` such that `step^[k] n < 10`, cast to `ℤ`, or `-1` if no such `k`
  exists (i.e., if a single-digit number is never reached).
- Whenever `r ≥ 10` contains a zero digit, `step r ∈ {0, 1}` (both `< 10`) under standard
  `Nat.pow` (`0 ^ 0 = 1`), and likewise `< 10` under the PARI program shortcut `f r = 0` or under
  `0 ^ 0 = 0`; hence `a n` is identical under all three conventions.
- `max(a(n)) = 4` is stated as `IsGreatest (Set.range a) 4`, i.e., `4` is attained by `a` and
  `a n ≤ 4` for all `n : ℕ`.
-/

namespace OMA.S_oeis_a175424

open Classical

/-- One iteration step (A175420): given decimal digits `D_1, ..., D_k` of `n` (most to least
significant), computes `(((D_k ^ D_(k-1)) ^ D_(k-2)) ^ ...) ^ D_1`, with `step 0 = 0`. -/
def step (n : ℕ) : ℕ :=
  match Nat.digits 10 n with
  | [] => 0
  | d :: ds => ds.foldl (· ^ ·) d

/-- A175424(n): the least number of iterations of `step` starting from `n` needed to reach a
single-digit number (`< 10`), or `-1` if a single-digit number is never reached. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, step^[k] n < 10 then (Nat.find h : ℤ) else -1

theorem main : IsGreatest (Set.range a) 4 := by
  sorry

end OMA.S_oeis_a175424
