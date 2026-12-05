import Mathlib

/-!
# OEIS A265099: least k with floor(2^A006666(k) / 3^A006667(k)) - k = n

Source: https://oeis.org/A265099
Credit: @max-otc

Claim (conjecture): for every n ≥ 0 there exists k ≥ 1 with
floor(2^h(k) / 3^t(k)) - k = n, where h(k) and t(k) are the numbers of halving
and tripling steps for k to reach 1 in the 3x+1 problem (A006666, A006667).
Conventions: k ranges over positive integers; n starts at 0 (OEIS offset 0).
The step counts are taken up to the first arrival at 1 (via sInf of the arrival times).
For k that never reach 1 (the OEIS value -1), sInf gives 0 and the counts are 0.
Such k can only give n = 0 with k = 1, which does reach 1, so this is harmless.
The sequence itself (the least such k) is not defined here, only its existence for all n.
-/

namespace OMA.S_oeis_a265099

/-- One step of the 3x+1 map. -/
def collatzStep (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- Number of steps for k to first reach 1 (0 if it never does). -/
noncomputable def steps (k : ℕ) : ℕ := sInf {t : ℕ | collatzStep^[t] k = 1}

/-- Number of halving steps before first reaching 1 (A006666). -/
noncomputable def halvings (k : ℕ) : ℕ :=
  ((List.range (steps k)).filter (fun i => collatzStep^[i] k % 2 = 0)).length

/-- Number of tripling steps before first reaching 1 (A006667). -/
noncomputable def triplings (k : ℕ) : ℕ := steps k - halvings k

/-- For every n there is a positive k with floor(2^h(k)/3^t(k)) - k = n. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
    (((2 ^ halvings k / 3 ^ triplings k : ℕ) : ℤ) - (k : ℤ) = (n : ℤ)) := by
  sorry

end OMA.S_oeis_a265099
