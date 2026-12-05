import Mathlib

/-!
# A279040: Even numbers 2k such that the smallest prime p satisfying p+q=2k (q prime) is greater than or equal to sqrt(k).

Source: https://oeis.org/A279040
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A279040 (Corinna Regina Böger, Dec 04 2016): It is
conjectured that a(230) = 503222 is the last term.

Conventions:
* The sequence has offset 1 (data 4, 6, 8, 10, 12, 14, 16, 18, 24, 28, 30, 36, ...).
* m = 2k is a term when the smallest prime p such that 2k - p is prime exists (`IsLeast`) and p >=
  sqrt(k), written k <= p^2 (predicate `T`).
* `503222 is the last term` says that 503222 is a term and every term is at most 503222.
-/

namespace OMA.S_oeis_a279040

/-- m is a term of A279040. -/
def T (m : ℕ) : Prop :=
  ∃ k p : ℕ, m = 2 * k ∧ IsLeast {p : ℕ | p.Prime ∧ (2 * k - p).Prime} p ∧ k ≤ p ^ 2

/-- The conjecture recorded in A279040. -/
theorem main : T 503222 ∧ ∀ m : ℕ, T m → m ≤ 503222 := by
  sorry

end OMA.S_oeis_a279040
