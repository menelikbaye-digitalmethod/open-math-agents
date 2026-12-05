import Mathlib

/-!
# A117149: trajectory of 4 under k -> A094077(k) is not periodic

Source: https://oeis.org/A117149
Credit: @max-otc

Claim: the trajectory 4, A094077(4), A094077(A094077(4)), ... is not periodic.
Conventions: A094077 has offset 1, with a(1)=1, a(n)=a(n-1)+n for n even, and for n odd a(n) is the
smallest positive integer not yet appearing. The trajectory has offset 0 and starts at 4.
'Periodic' is read as purely periodic: there is p>0 with t(n+p)=t(n) for all n.
Not stated here: nothing.
-/

namespace OMA.S_oeis_a117149

/-- State after producing A094077 at index m+1: the latest term and the set of terms used so far. -/
noncomputable def st : ℕ → ℕ × Finset ℕ
  | 0 => (1, {1})
  | m + 1 =>
    let p := st m
    let v := if (m + 2) % 2 = 0 then p.1 + (m + 2) else sInf {x : ℕ | 0 < x ∧ x ∉ p.2}
    (v, insert v p.2)

/-- A094077(n), offset 1. -/
noncomputable def A094077 (n : ℕ) : ℕ := (st (n - 1)).1

/-- Trajectory of 4 under k -> A094077(k), offset 0. -/
noncomputable def traj : ℕ → ℕ
  | 0 => 4
  | n + 1 => A094077 (traj n)

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, traj (n + p) = traj n := by
  sorry

end OMA.S_oeis_a117149
