import Mathlib

/-!
# A113702: trajectory of 10 under k -> A111273(k)

Source: https://oeis.org/A113702
Credit: @max-otc

Conjecture: the trajectory of 10 under the map k -> A111273(k) is not periodic.
A111273(n) (offset 1) is the smallest divisor of the triangular number n(n+1)/2 not already among the earlier terms.
Conventions: the trajectory starts at t 0 = 10 (OEIS offset 0). Periodic means there is p > 0 with t (n+p) = t n for all n.
The map is built from the list of the first n terms of A111273, with sInf on ℕ as the minimum of the allowed divisors.
-/

namespace OMA.S_oeis_a113702

/-- `termsList n` is the list of the first `n` terms of A111273 (indices 1..n). -/
noncomputable def termsList : ℕ → List ℕ
  | 0 => []
  | n + 1 => termsList n ++ [sInf {d : ℕ | d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ termsList n}]

/-- A111273(n) for n ≥ 1: the n-th term of the list. -/
noncomputable def A111273 (n : ℕ) : ℕ := (termsList n).getD (n - 1) 0

/-- The trajectory of 10 under k -> A111273(k), with offset 0. -/
noncomputable def traj : ℕ → ℕ
  | 0 => 10
  | k + 1 => A111273 (traj k)

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, traj (n + p) = traj n := by
  sorry

end OMA.S_oeis_a113702
