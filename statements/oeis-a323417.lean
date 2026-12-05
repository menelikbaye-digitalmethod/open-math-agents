import Mathlib

/-!
# OEIS A323417: when a prime-based mapping reaches 0

Source: https://oeis.org/A323417
Credit: @max-otc

Claim: for every n ≥ 0, the trajectory n_0 = n, n_i = n_{i-1} + p_i if p_i > n_{i-1}, else n_{i-1} - p_i (p_i the i-th prime, p_1 = 2) reaches 0 at some step k > 0. This is the conjecture a(n) > 0 for all n, i.e. a(n) ≠ -1.
Conventions: offset 0, n ranges over all natural numbers; the i-th prime is Nat.nth Nat.Prime (i-1).
-/

namespace OMA.S_oeis_a323417

/-- The trajectory: `traj n 0 = n`, and step `i+1` uses the `(i+1)`-th prime `Nat.nth Nat.Prime i`,
adding it if it exceeds the current value, subtracting it otherwise. -/
noncomputable def traj (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 =>
    if Nat.nth Nat.Prime i > traj n i then traj n i + Nat.nth Nat.Prime i
    else traj n i - Nat.nth Nat.Prime i

theorem main : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ traj n k = 0 := by
  sorry

end OMA.S_oeis_a323417
