import Mathlib

/-!
# A346385: a(n) = f(n,n) where f(0,n) = f(n,0) = n^n and f(m,n) = f(m-1,n) + f(m,n-1) + f(m-1,n-1).

Source: https://oeis.org/A346385

José María Grau Ribas (Jul 14 2021), in the comments of A346385:
  a(n+1)/a(n) ~ e*n (conjectured).

Only this comment is stated. The separate conjectured linear recurrence of order 6 in the formula
section of the entry is a different claim and is not part of this statement.

Conventions:
* `f` is defined by the entry's name: f(0,n) = n^n, f(m,0) = m^m, and
  f(m,n) = f(m-1,n) + f(m,n-1) + f(m-1,n-1) for m, n ≥ 1 (so f(0,0) = 0^0 = 1). Offset 0:
  a(n) = f(n,n). (The Mathematica program of the entry uses m! on the border f(m,0); the DATA
  section agrees with the name, with n^n on both borders, and that is what is formalized.)
* `e` is `Real.exp 1` and `~` is `Asymptotics.IsEquivalent` as `n → ∞`, for the real quotient
  a(n+1)/a(n) and the function e*n (all terms are positive).

Numerical check: a Python copy of the definition gives 1, 3, 19, 151, 1439, 16651, 234651,
3966271, 78504063, 1778555587, ...; compared with DATA: identical for all 19 terms. The ratio
a(n+1)/(n*a(n)) is about 2.8253 at n = 10, 2.7317 at n = 100 and 2.7228 at n = 299.
-/

namespace OMA.S_oeis_a346385

open Filter Asymptotics

/-- The array of the entry: borders n^n, Delannoy recursion inside. -/
def f : ℕ → ℕ → ℕ
  | 0, n => n ^ n
  | m + 1, 0 => (m + 1) ^ (m + 1)
  | m + 1, n + 1 => f m (n + 1) + f (m + 1) n + f m n

/-- A346385 (offset 0): the main diagonal of `f`. -/
def a (n : ℕ) : ℕ := f n n

/-- The conjecture a(n+1)/a(n) ~ e*n. -/
theorem main : IsEquivalent atTop (fun n : ℕ => (a (n + 1) : ℝ) / a n)
    (fun n : ℕ => Real.exp 1 * n) := by
  sorry

end OMA.S_oeis_a346385
