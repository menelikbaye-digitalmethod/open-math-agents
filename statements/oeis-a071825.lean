import Mathlib

/-!
# A071825: Excess of integers <= n with gpf ≡ 3 (mod 4) over gpf ≡ 1 (mod 4)

Source: https://oeis.org/A071825
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture (strong form):
Let `a(n)` be the number of integers `1 ≤ m ≤ n` whose largest prime factor is `≡ 3 (mod 4)`
minus the number of integers `1 ≤ m ≤ n` whose largest prime factor is `≡ 1 (mod 4)`.
Then for all sufficiently large `n`, `a(n) > 2 * sqrt(n)`.

Conventions:
- `gpf m` is `m.primeFactors.sup id`.
-/

namespace OMA.S_oeis_a071825

def gpf (m : ℕ) : ℕ :=
  m.primeFactors.sup id

def countMod4 (n r : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun m => gpf m % 4 = r).card

theorem main :
    Filter.Eventually
      (fun n : ℕ => (countMod4 n 3 : ℝ) - (countMod4 n 1 : ℝ) > 2 * Real.sqrt (n : ℝ))
      Filter.atTop := by
  sorry

end OMA.S_oeis_a071825
