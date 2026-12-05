import Mathlib

/-!
# OEIS A132946: trajectory of 13 under A132948 is not periodic

Source: https://oeis.org/A132946
Credit: @max-otc

Claim: the sequence a(0)=13, a(i+1)=A132948(a(i)) is not periodic.
A132948(n) (offset 1) is the smallest k not occurring earlier among the terms such that k divides prime(n)-1.
Conventions: the sequence is indexed from 0. Periodic means there is p > 0 with a(i+p) = a(i) for all i ≥ 0.
Not stated here: eventual periodicity (only pure periodicity is stated).
-/

namespace OMA.S_oeis_a132946

/-- Smallest positive k not in `u` dividing (m+1)-th prime minus 1. -/
noncomputable def stepFrom (u : Finset ℕ) (m : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ u ∧ k ∣ Nat.nth Nat.Prime m - 1}

/-- The set of the first m values of A132948. -/
noncomputable def used : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 => insert (stepFrom (used m) m) (used m)

/-- A132948 with offset 1. -/
noncomputable def A132948 (n : ℕ) : ℕ := stepFrom (used (n - 1)) (n - 1)

/-- A132946: trajectory of 13 under A132948. -/
noncomputable def traj : ℕ → ℕ
  | 0 => 13
  | i + 1 => A132948 (traj i)

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, traj (n + p) = traj n := by
    sorry

end OMA.S_oeis_a132946
