import Mathlib

/-!
# OEIS A358704: m such that the prime-divisor sum and the nonprime-divisor sum of m^2+1 are prime

Source: https://oeis.org/A358704
Credit: Sudharsan Rajendiran

A358704 lists the numbers m such that p(m), the sum of the prime divisors of m^2+1, and q(m), the
sum of the nonprime divisors of m^2+1 (including 1 and m^2+1), are both prime:
3, 9, 172, 309, 327, .... Michel Lagneau (Nov 2022) considers the subsequence b(n) of terms with
q/p < 2 (3, 9, 309, 699, 819, ...) and conjectures: when b(n) tends to infinity, q/p tends to 2.

We state this as a limit along the set B of such terms: the ratio q(m)/p(m) tends to 2 as m tends
to infinity within B (the filter atTop restricted to B). The conjecture is stated as given; it does
not assert that B is infinite (if B were finite, the limit statement would hold vacuously).
-/

namespace OMA.S_oeis_a358704

/-- p(m): the sum of the prime divisors of m^2+1. -/
def p (m : ℕ) : ℕ := ((m ^ 2 + 1).divisors.filter Nat.Prime).sum id

/-- q(m): the sum of the nonprime divisors of m^2+1 (1 and m^2+1 included). -/
def q (m : ℕ) : ℕ := ((m ^ 2 + 1).divisors.filter fun d : ℕ => ¬ d.Prime).sum id

/-- m is a term of A358704. -/
def IsTerm (m : ℕ) : Prop := 1 ≤ m ∧ (p m).Prime ∧ (q m).Prime

/-- The subsequence b: terms of A358704 with q/p < 2. -/
def B : Set ℕ := {m | IsTerm m ∧ q m < 2 * p m}

theorem main :
    Filter.Tendsto (fun m => (q m : ℝ) / (p m : ℝ)) (Filter.atTop ⊓ Filter.principal B)
      (nhds 2) := by
  sorry

end OMA.S_oeis_a358704
