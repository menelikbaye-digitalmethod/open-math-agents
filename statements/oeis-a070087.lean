import Mathlib

/-!
# The density of falling largest prime factors

Source: https://oeis.org/A070087
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

Let `P(n)` be the largest prime factor of `n`, with the convention
`P(1) = 1` used by OEIS A006530.  OEIS A070087 consists of the integers `n`
for which `P(n) > P(n + 1)`.

Erdős conjectured that this sequence has asymptotic natural density `1/2`.
The theorem below states that the proportion of such integers in
`{1, ..., N}` tends to `1/2` as `N` tends to infinity.
-/

namespace OMA.S_oeis_a070087

/-- The largest prime factor of `n`, with `P(1) = 1`. -/
noncomputable def largestPrimeFactor (n : ℕ) : ℕ :=
  if n = 1 then 1
  else Nat.findGreatest (fun p => p.Prime ∧ p ∣ n) n

/-- The number of positive integers at most `N` with a falling largest prime factor. -/
noncomputable def countUpTo (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n =>
    largestPrimeFactor n > largestPrimeFactor (n + 1)).card

/-- A070087: the falling-largest-prime-factor set has density `1/2`. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => (countUpTo N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a070087
