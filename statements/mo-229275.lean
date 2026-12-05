import Mathlib

/-!
# Distribution of the relative position of the in-between prime

Source: https://mathoverflow.net/questions/229275
Credit: @jarrettbranch

Let `2 = p_0 < p_1 < ⋯` be the primes and `d_n = (p_n - p_{n-1}) / (p_{n+1} - p_{n-1})`, so that
`p_n = (1 - d_n) p_{n-1} + d_n p_{n+1}`. For reals `0 < a < b < 1`, the question asks to prove or
disprove `lim_{n→∞} (1/n) |{k ≤ n : a ≤ d_k ≤ b}| = b - a` (equidistribution of `d_n` in
`[0, 1]`, as predicted by the Cramér model).

Conventions:
* `p_n = Nat.nth Nat.Prime n` and `k` ranges over `1, …, n`.
* `main` states the equidistribution.
-/

namespace OMA.S_mo_229275

open Filter Topology

/-- `d_n`. -/
noncomputable def d (n : ℕ) : ℝ :=
  ((Nat.nth Nat.Prime n : ℝ) - Nat.nth Nat.Prime (n - 1)) /
    ((Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime (n - 1))

/-- The equidistribution asked for in mo-229275. -/
theorem main : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter fun k => a ≤ d k ∧ d k ≤ b).card : ℝ) / n)
      atTop (𝓝 (b - a)) := by
  sorry

end OMA.S_mo_229275
