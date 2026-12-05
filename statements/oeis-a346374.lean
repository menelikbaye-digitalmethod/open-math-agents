import Mathlib

/-!
# A346374: a(n) = f(n,n) where f(0,n) = f(n,0) = n! and f(m,n) = f(m-1,n) + f(m,n-1) + f(m-1,n-1).

Source: https://oeis.org/A346374
Credit: @xor2k

José María Grau Ribas (Jul 14 2021), in the comments of A346374:
  a(n+1)/a(n) ~ n (conjectured).

Only this comment is stated. The separate conjectured linear recurrence of order 6 in the formula
section of the entry is a different claim and is not part of this statement.

Conventions:
* `f` is defined by the entry's own recursion: f(0,n) = n!, f(m,0) = m!, and
  f(m,n) = f(m-1,n) + f(m,n-1) + f(m-1,n-1) for m, n ≥ 1 (so f(0,0) = 0! = 1). Offset 0:
  a(n) = f(n,n).
* `~` is `Asymptotics.IsEquivalent` as `n → ∞`, for the real quotient a(n+1)/a(n) and the
  function n (all terms are positive).

Numerical check: a Python copy of the definition gives 1, 3, 15, 85, 511, 3221, 21339, 149969,
1133215, 9343525, 85089883, 860979329, 9665236335, ...; compared with DATA: identical for all 22
terms.
-/

namespace OMA.S_oeis_a346374

open Filter Asymptotics

/-- The array of the entry: factorial borders, Delannoy recursion inside. -/
def f : ℕ → ℕ → ℕ
  | 0, n => n.factorial
  | m + 1, 0 => (m + 1).factorial
  | m + 1, n + 1 => f m (n + 1) + f (m + 1) n + f m n

/-- A346374 (offset 0): the main diagonal of `f`. -/
def a (n : ℕ) : ℕ := f n n

/-- The conjecture a(n+1)/a(n) ~ n. -/
theorem main : IsEquivalent atTop (fun n : ℕ => (a (n + 1) : ℝ) / a n) (fun n : ℕ => (n : ℝ)) := by
  sorry

end OMA.S_oeis_a346374
