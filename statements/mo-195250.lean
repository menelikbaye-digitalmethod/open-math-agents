import Mathlib

/-!
# Primes and parity: intervals with an odd number of primes

Source: https://mathoverflow.net/questions/195250
Credit: @petepp2

Motivated by Polymath4, question 1: for an integer `N`, consider the intervals
`[N, 2N], [2N, 3N], …, [kN, (k+1)N]`. What is the smallest `k` for which one can guarantee that one
of these intervals contains an odd number of primes? Cramér's probabilistic model suggests that
`k = a log N` works for every `N` and some constant `a`, while known results only give `k`
exponential in `N`.

We state the Cramér-model prediction: there is `a > 0` such that for every `N ≥ 2` some interval
`[jN, (j+1)N]` with `1 ≤ j ≤ a log N` contains an odd number of primes.
-/

namespace OMA.S_mo_195250

/-- The number of primes in the closed interval `[a, b]`. -/
def primesIn (a b : ℕ) : ℕ := ((Finset.Icc a b).filter Nat.Prime).card

/-- MathOverflow 195250, question 1 (Cramér-model prediction). -/
theorem main : ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 2 ≤ N →
    ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ a * Real.log N ∧ Odd (primesIn (j * N) ((j + 1) * N)) := by
  sorry

end OMA.S_mo_195250
