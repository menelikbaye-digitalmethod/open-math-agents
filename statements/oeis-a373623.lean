import Mathlib

/-!
# OEIS A373623: share a factor with the most recent term of the opposite parity

Source: https://oeis.org/A373623
Credit: Sudharsan Rajendiran

A373623: `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the smallest unused positive number that
shares a factor with the most recently appearing even number if `a(n-1)` is odd, and with the most
recently appearing odd number if `a(n-1)` is even. Scott R. Shannon (June 2024) conjectures that
the sequence is a permutation of the positive numbers.

Conventions: `terms k = [a(k+3), ..., a(1)]` (newest first, `terms 0 = [3, 2, 1]`); the most
recent term of the required parity is the first such entry of the list (`List.find?`); sharing a
factor is `1 < Nat.gcd`; the next term is an `sInf` over `ℕ`. This reproduces the first 3000
b-file terms. The other comments (gradients of lines, runs of even or odd terms) are not precise
claims and are not stated. The permutation conjecture is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a373623

/-- The most recent term (head side of `l`) whose parity is opposite to that of the newest term. -/
def target (l : List ℕ) : ℕ :=
  (l.find? fun x => x % 2 != l.headD 0 % 2).getD 0

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {v | 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v (target l)}

/-- `terms k = [a(k+3), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A373623(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := if n ≤ 3 then n else (terms (n - 3)).headD 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a373623
