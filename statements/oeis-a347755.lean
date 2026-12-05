import Mathlib

/-!
# OEIS A347755: least k not among A347113(1..n)

Source: https://oeis.org/A347755
Credit: Sudharsan Rajendiran

A347113: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused positive number `k` such that
`k ≠ j` and `gcd(k, j) ≠ 1`, where `j = a(n-1) + 1`. A347755(n) is the least `k ≥ 1` that does not
appear among `A347113(m)`, `1 ≤ m ≤ n` (offset 0, with `A347755(0) = 1`). The OEIS entry conjectures
that all terms are in A008578, i.e. are 1 or a prime. We state: for every `n ≥ 0`, A347755(n) is 1
or prime.

Conventions: `terms k = [A347113(k+1), ..., A347113(1)]` (newest first), `terms 0 = [1]`;
`next l` is the least `k ≥ 1` not in `l` with `k ≠ head l + 1` and `gcd(k, head l + 1) > 1`
(taken as `sInf`; e.g. `2 * (head l + 1) * m` for large `m` qualifies). The first `n` terms of
A347113 form `terms (n - 1)` for `n ≥ 1`; `A347755(n)` is `sInf` of the positive numbers not in
`terms (n - 1)` for `n ≥ 1`, and `A347755(0) = 1`.
-/

namespace OMA.S_oeis_a347755

/-- The next term of A347113 after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ 1 < Nat.gcd k (l.headD 0 + 1)}

/-- `terms k = [A347113(k+1), ..., A347113(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A347755(n): the least `k ≥ 1` not among `A347113(1..n)` (`A347755(0) = 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else sInf {k : ℕ | 0 < k ∧ k ∉ terms (n - 1)}

theorem main : ∀ n : ℕ, a n = 1 ∨ (a n).Prime := by
  sorry

end OMA.S_oeis_a347755
