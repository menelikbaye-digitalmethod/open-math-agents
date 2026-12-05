import Mathlib

/-!
# OEIS A213187: a Goldbach-type map whose iterates reach 4

Source: https://oeis.org/A213187
Credit: Sudharsan Rajendiran

A213187(n) = `(p + 1)/2` if `4 ∣ p + 1`, and `p` otherwise, where `p` is the least prime `> n` with
`2(n + 1) - p` prime (offset 1; data 2, 2, 5, 5, 4, 4, 6, 6, 13, 6, ...).
Zhi-Wei Sun conjectured (Feb 2013): if `b(1) > 2` is an integer and `b(k+1) = a(b(k))`, then
`b(n) = 4` for some `n > 0`. We state: for every integer `b ≥ 3` some iterate `a^[k] b` equals 4
(`k = n - 1`).

Conventions: `p n := sInf {q | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}`; the natural-number
subtraction is harmless since `(2 * (n + 1) - q).Prime` forces `q < 2 * (n + 1)`. Such `q` exists by
the Goldbach-type statements behind the entry; if it did not, `sInf` would give 0.
-/

namespace OMA.S_oeis_a213187

/-- The least prime `q > n` with `2(n + 1) - q` prime. -/
noncomputable def p (n : ℕ) : ℕ :=
  sInf {q | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}

/-- A213187(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  if 4 ∣ p n + 1 then (p n + 1) / 2 else p n

theorem main : ∀ b : ℕ, 3 ≤ b → ∃ k : ℕ, a^[k] b = 4 := by
  sorry

end OMA.S_oeis_a213187
