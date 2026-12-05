import Mathlib

/-!
# A348123: Starts of runs of 3 consecutive numbers that have more nonunitary than unitary prime divisors (A348121).

Source: https://oeis.org/A348123
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A348123 (Amiram Eldar, Oct 01 2021), second comment: It
is conjectured that there are no runs of 3 consecutive numbers that are powerful (A001694)

Conventions:
* The sequence has offset 1 (data 959075, 1492775, 5038523, 5132699, 9905300, 38002831, 40441023,
  50473575, 67706631, 80108775, 81355923, 109436875, ...).
* A powerful number (A001694) is a positive integer m such that p^2 divides m for every prime p
  dividing m (1 is powerful); this is the predicate `Powerful`. The conjecture says that no three
  consecutive integers n, n+1, n+2 are all powerful.
-/

namespace OMA.S_oeis_a348123

/-- m is powerful (A001694). -/
def Powerful (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- The conjecture recorded in A348123. -/
theorem main : ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  sorry

end OMA.S_oeis_a348123
