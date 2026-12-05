import Mathlib

/-!
# OEIS A187142

Source: https://oeis.org/A187142
Credit: @saques

A187142: smallest number `k` such that the continued fraction expansion of `sqrt(k)` contains `n`
distinct numbers (offset 1). Data: 1, 2, 7, 14, 19, 61, 94, 151, 211, 436, 604, 844, 919, …

Conjecture (Chai Wah Wu, Oct 04 2019): `a(n)` is of the form `p`, `2*p` or `4*p`, where `p` is
prime.

## Formalization notes

* The continued fraction expansion of `sqrt(k)` is the regular continued fraction
  `GenContFract.of (Real.sqrt k)`: its terms are the integer part `.h` and the partial
  denominators `b` of the pairs in `.s` (all partial numerators are `1`). For a perfect square
  `k` the expansion is just `[sqrt k]`. The distinct numbers in the expansion form the set
  `cfTerms k`, and the condition is that this set has exactly `n` elements.
* `k` ranges over positive integers, as in the data (`a(1) = 1`).
* `a(1) = 1` is not of the form `p`, `2p` or `4p`, so the conjecture is read for `n ≥ 2`,
  the only reading consistent with the listed data.
-/

namespace OMA.S_oeis_a187142

/-- The set of distinct numbers in the continued fraction expansion of `sqrt k`. -/
noncomputable def cfTerms (k : ℕ) : Set ℝ :=
  insert (GenContFract.of (Real.sqrt k)).h
    {b | ∃ i p, (GenContFract.of (Real.sqrt k)).s.get? i = some p ∧ p.b = b}

/-- `a(n)`: the smallest positive `k` whose expansion of `sqrt k` has exactly `n` distinct
numbers. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ (cfTerms k).ncard = n}

/-- Conjecture: for `n ≥ 2`, `a(n)` is `p`, `2p` or `4p` for some prime `p`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ p : ℕ, p.Prime ∧ (a n = p ∨ a n = 2 * p ∨ a n = 4 * p) := by
  sorry

end OMA.S_oeis_a187142
