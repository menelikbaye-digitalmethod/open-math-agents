import Mathlib

/-!
# OEIS A090365: shifts 1 place left under INVERT of BINOMIAL of itself

Source: https://oeis.org/A090365
Credit: Sudharsan Rajendiran

A090365 is the sequence (offset 0, `a(0) = 1`) that shifts 1 place left under the INVERT transform of
the BINOMIAL transform of itself. Mikhail Kurkov conjectured (Jan 11 2022) that
`a(n) = b(2^(n-1) - 1)` for `n > 0`, where `b(0) = 1` and, for `n > 0`,
`b(n) = b((n - 2^f(n))/2) + b(floor((2n - 2^f(n))/2)) + b(A025480(n-1))` with `f(n) = A007814(n)`
the 2-adic valuation of `n`, and `A025480(2m) = m`, `A025480(2m+1) = A025480(m)`.

Conventions: the BINOMIAL transform of `a` is `c(k) = ∑_{j=0..k} C(k,j) a(j)`; INVERT of `c` (read
with offset 1, as in the g.f. `A(x) = 1/(1 - x A(x/(1-x))/(1-x))`) shifted left by one place gives
`a(0) = 1` and `a(n+1) = ∑_{k=0..n} c(k) a(n-k)`. Since both `a` and `b` are uniquely determined by
their recursions (all recursive arguments are strictly smaller), we state the conjecture for every
pair of functions `a, b : ℕ → ℕ` satisfying these defining recursions; the division `/ 2` is natural
number (floor) division, which is exact in the first argument and the stated floor in the second.
-/

namespace OMA.S_oeis_a090365

/-- A025480: `a(2n) = n`, `a(2n+1) = a(n)`. -/
def A025480 (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then n / 2 else A025480 (n / 2)
decreasing_by omega

/-- The defining recursion of A090365: `a(0) = 1` and `a(n+1) = ∑_{k=0..n} c(k) a(n-k)`, where
`c(k) = ∑_{j=0..k} C(k,j) a(j)` is the BINOMIAL transform of `a`. -/
def IsA090365 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n, a (n + 1) =
    ∑ k ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (k + 1), k.choose j * a j) * a (n - k)

/-- Kurkov's auxiliary sequence `b`: `b(0) = 1` and, for `n > 0`,
`b(n) = b((n - 2^f(n))/2) + b(floor((2n - 2^f(n))/2)) + b(A025480(n-1))` with `f(n) = A007814(n)`. -/
def IsKurkovB (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ ∀ n, 0 < n → b n =
    b ((n - 2 ^ padicValNat 2 n) / 2) + b ((2 * n - 2 ^ padicValNat 2 n) / 2) + b (A025480 (n - 1))

theorem main : ∀ a b : ℕ → ℕ, IsA090365 a → IsKurkovB b →
    ∀ n, 0 < n → a n = b (2 ^ (n - 1) - 1) := by
  sorry

end OMA.S_oeis_a090365
