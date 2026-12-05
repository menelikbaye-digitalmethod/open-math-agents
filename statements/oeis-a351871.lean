import Mathlib

/-!
# OEIS A351871: a(n) = gcd(a(n-1), a(n-2)) + (a(n-1) + a(n-2))/gcd(a(n-1), a(n-2))

Source: https://oeis.org/A351871
Credit: Sudharsan Rajendiran

A351871: `a(1) = 1`, `a(2) = 2`, `a(n) = g + (a(n-1) + a(n-2))/g` with `g = gcd(a(n-1), a(n-2))`; it
is eventually periodic. Robert Gerbicz (Sep 2022) considered arbitrary positive initial terms
`a(1), a(2)` with the same recursion: if both are odd, all terms are odd; otherwise, of every two
consecutive terms at least one is even. He conjectured that in the first group the sequence always
goes to infinity, and in the second group it always goes to a cycle. We state both parts, for all
positive initial terms.

Conventions: `st x y k` is the pair `(a(k+1), a(k+2))` for initial terms `x, y`;
`term x y k = a(k+1)`. Going to infinity is `Filter.Tendsto` to `atTop`; going to a cycle is
eventual periodicity: some `N` and `P > 0` with `a(n + P) = a(n)` for all `n ≥ N`.
-/

namespace OMA.S_oeis_a351871

/-- The pair of consecutive terms `(a(k+1), a(k+2))` for initial terms `x, y`. -/
def st (x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x, y)
  | k + 1 =>
    ((st x y k).2,
      Nat.gcd (st x y k).1 (st x y k).2 + ((st x y k).1 + (st x y k).2) / Nat.gcd (st x y k).1 (st x y k).2)

/-- `term x y k = a(k+1)`. -/
def term (x y k : ℕ) : ℕ := (st x y k).1

theorem main :
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      (Odd x ∧ Odd y → Filter.Tendsto (term x y) Filter.atTop Filter.atTop) ∧
      (¬ (Odd x ∧ Odd y) → ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n) := by
  sorry

end OMA.S_oeis_a351871
