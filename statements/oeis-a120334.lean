import Mathlib

/-!
# A120334: Odd primes satisfying at least one criterion of the New Mersenne conjecture

Source: https://oeis.org/A120334
Credit: @eltociear

The entry lists the odd primes satisfying at least one of the criteria considered in the
New Mersenne conjecture, and links Chris K. Caldwell's page on the New Mersenne Prime
Conjecture (https://t5k.org/mersenne/NewMersenneConjecture.html). That conjecture
(Bateman, Selfridge and Wagstaff, 1989) states: for any odd prime `p`, if any two of the
three conditions
  (C1) `p = 2^k +- 1` or `p = 4^k +- 3` for some integer `k >= 1`,
  (C2) `2^p - 1` is prime (a Mersenne prime),
  (C3) `(2^p + 1)/3` is prime (a Wagstaff prime)
hold, then so does the third. `main` states exactly that: each pair of conditions implies
the remaining one.

Checked numerically: no odd prime `p < 1200` satisfies exactly two of the three
conditions; the conjecture is known to hold for all `p <= 10^7` (Caldwell's page).
-/

namespace OMA.S_oeis_a120334

/-- (C1) `p` is `2^k +- 1` or `4^k +- 3` for some `k >= 1`. -/
def IsNearPower (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (p = 2 ^ k + 1 ∨ p = 2 ^ k - 1 ∨ p = 4 ^ k + 3 ∨ p = 4 ^ k - 3)

/-- (C2) `2^p - 1` is prime, i.e. `p` is the exponent of a Mersenne prime. -/
def MersenneExp (p : ℕ) : Prop := (2 ^ p - 1).Prime

/-- (C3) `(2^p + 1)/3` is prime, i.e. `p` is the exponent of a Wagstaff prime. -/
def WagstaffExp (p : ℕ) : Prop := ((2 ^ p + 1) / 3).Prime

theorem main :
    ∀ p : ℕ, Odd p → p.Prime →
      ((IsNearPower p ∧ MersenneExp p → WagstaffExp p) ∧
       (MersenneExp p ∧ WagstaffExp p → IsNearPower p) ∧
       (WagstaffExp p ∧ IsNearPower p → MersenneExp p)) := by
  sorry

end OMA.S_oeis_a120334
