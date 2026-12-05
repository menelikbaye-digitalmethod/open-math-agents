import Mathlib

/-!
# OEIS A280717: iterated maximal prime value of x^2 - p*x + p^2

Source: https://oeis.org/A280717
Credit: @max-otc

Starting from p = 3, the next term is the maximum prime among the values P(x) = x^2 - p*x + p^2 for 0 < x < p.
The conjecture is that the sequence is well defined, i.e. that for every term p = a(n), n ≥ 1, at least one such value P(x) is prime, so the set S is nonempty.
Conventions: offset 1, a(1) = 3. P(x) is computed in ℕ as x^2 + p^2 - p*x, which is exact because p*x ≤ p^2 for x < p. The next-term map uses Finset.sup, which would give 0 on an empty set, so the conjecture is stated as nonemptiness of S at every term.
-/

namespace OMA.S_oeis_a280717

/-- The value of P(x) = x^2 - p*x + p^2 for 0 < x < p, computed in ℕ without truncation issues. -/
def P (p x : ℕ) : ℕ := x ^ 2 + p ^ 2 - p * x

/-- The next term: the maximal prime value P(x) for 0 < x < p (0 if there is none). -/
def next (p : ℕ) : ℕ := ((Finset.Ioo 0 p).filter (fun x => (P p x).Prime)).sup (fun x => P p x)

/-- Auxiliary sequence starting at index 0 with value 3. -/
def s : ℕ → ℕ
  | 0 => 3
  | n + 1 => next (s n)

/-- A280717 with offset 1: a(1) = 3, a(n+1) = next (a n). -/
def a (n : ℕ) : ℕ := s (n - 1)

/-- The sequence is well defined: for every n ≥ 1, some x with 0 < x < a n makes P(x) prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, 0 < x ∧ x < a n ∧ (P (a n) x).Prime := by
  sorry

end OMA.S_oeis_a280717
