import Mathlib

/-!
# OEIS A332541: Denominators of coefficients in a series for Euler's constant gamma

Source: https://oeis.org/A332541
Credit: Sudharsan Rajendiran

A332541 (offset 0) lists the denominators of coefficients in a series for Euler's constant from
Blagouchine and Coppo, given by the entry's Mathematica program (Vaclav Kotesovec): `a(0) = 1` and,
for `n >= 1`, `a(n)` is the denominator of `2 * (Sum_{k=1..n} g(k) g(n+2-k)) / (n+1)`, where
`g(n) = -(-1)^n * (Sum_{j=1..n} s(n,j)/(j+1)) / n!` are the Gregory coefficients and `s(n,j)` are the
signed Stirling numbers of the first kind. Ivan N. Ianakiev conjectured (Feb 17 2020) that for
`n > 0`, `a(n)` is a Zumkeller number (A083207): its positive divisors can be partitioned into two
sets with equal sums.

Conventions: `s` is defined by `s(0,0) = 1`, `s(0,k+1) = 0`, `s(n+1,0) = 0`,
`s(n+1,k+1) = s(n,k) - n s(n,k+1)`. Zumkeller: there is a subset of the divisors whose sum is half
of the sum of all divisors.
-/

namespace OMA.S_oeis_a332541

/-- Signed Stirling numbers of the first kind. -/
def s : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => s n k - n * s n (k + 1)

/-- The Gregory coefficient `g(n) = -(-1)^n * (Sum_{j=1..n} s(n,j)/(j+1)) / n!`. -/
def g (n : ℕ) : ℚ :=
  -(-1) ^ n * (∑ j ∈ Finset.Icc 1 n, (s n j : ℚ) / (j + 1)) / (Nat.factorial n : ℚ)

/-- A332541(n). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else (2 * (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) / (n + 1)).den

/-- `m` is a Zumkeller number. -/
def IsZumkeller (m : ℕ) : Prop :=
  ∃ t ⊆ m.divisors, 2 * t.sum id = m.divisors.sum id

theorem main : ∀ n : ℕ, 0 < n → IsZumkeller (a n) := by
  sorry

end OMA.S_oeis_a332541
