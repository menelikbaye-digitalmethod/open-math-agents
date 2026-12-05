import Mathlib

/-!
# Are the prime gaps 2 and 4 equally common?

Source: https://mathoverflow.net/questions/268498
Credit: @jarrettbranch

Let `p_1 < p_2 < ⋯` be the primes and `d_k = p_{k+1} - p_k`. Let `f(N)` be the number of
`1 ≤ k ≤ N` with `d_k = 2`, and `g(N)` the number with `d_k = 4`. *Numerical evidence suggests that
the ratio `f(N)/g(N)` tends to `1` as `N` tends to infinity*; the question asks whether this is a
known conjecture (it follows from the Hardy–Littlewood prime pairs conjecture).

Conventions:
* The `k`-th prime is `Nat.nth Nat.Prime (k - 1)`; `f N` and `g N` count `k ∈ [1, N]`.
* `main` states that `f(N)/g(N) → 1` (as reals; `g(N) > 0` for `N ≥ 3`).
-/

namespace OMA.S_mo_268498

open Filter Topology

/-- The number of `k ≤ N` with `p_{k+1} - p_k = d`. -/
noncomputable def count (d N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun k => Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k - 1) = d).card

/-- The conjecture of mo-268498. -/
theorem main : Tendsto (fun N : ℕ => (count 2 N : ℝ) / count 4 N) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_268498
