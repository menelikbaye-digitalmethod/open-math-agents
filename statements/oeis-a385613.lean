import Mathlib

/-!
# OEIS A385613: trajectories that never reach 0 end in a loop

Source: https://oeis.org/A385613

Credit: @max-otc

Claim: iterate x -> x^2 - 1 (x an odd prime), x -> floor(x/3) (x even), x -> x - 1 (otherwise).
If the trajectory of n never reaches 0 (a(n) = -1), then it is eventually periodic, i.e. n runs into a loop.
Conventions: n ranges over all naturals (offset 0); f 0 = 0 since 0 is even.
Formalised as: if f^[k] n ≠ 0 for all k, then there are k and p > 0 with f^[k+p] n = f^[k] n.
-/

namespace OMA.S_oeis_a385613

/-- The step map of A385613. -/
def f (x : ℕ) : ℕ :=
  if x.Prime ∧ Odd x then x ^ 2 - 1
  else if Even x then x / 3
  else x - 1

theorem main : ∀ n : ℕ, (∀ k : ℕ, f^[k] n ≠ 0) →
    ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n := by
  sorry

end OMA.S_oeis_a385613
