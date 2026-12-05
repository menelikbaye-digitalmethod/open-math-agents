import Mathlib

/-!
# Real-rootedness of set-partition polynomials counting big blocks

Source: https://mathoverflow.net/questions/462360
Credit: @jarrettbranch

Let `T_{n,j}(t) = Σ_π t^{blocks_j(π)}`, the sum over the set partitions `π` of `{1, …, n}`, where
`blocks_j(π)` is the number of blocks of `π` with at least `j` elements (`T_{n,1}` is the classical
real-rooted `Σ_k S(n,k) t^k`). *Conjecture: All `Q_{n,j}(t)` (and `T_{n,j}(t)`) are real-rooted*,
where `Q_{n,j} = t T_{n,j}`.

Conventions:
* Set partitions of `{1, …, n}` are `Finpartition (Finset.univ : Finset (Fin n))`; `T n j` is a real
  polynomial. Real-rooted means all complex roots are real; `T n j ≠ 0`, as the partition into
  singletons contributes a positive coefficient. `Q_{n,j}` has the same roots and `0`.
* `main` states the conjecture for `T_{n,j}`, for all `n` and all `j ≥ 1`.
-/

namespace OMA.S_mo_462360

open Polynomial

/-- The polynomial `T_{n,j}`. -/
noncomputable def T (n j : ℕ) : ℝ[X] :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)), X ^ (P.parts.filter fun b => j ≤ b.card).card

/-- The conjecture of mo-462360. -/
theorem main : ∀ n j : ℕ, 1 ≤ j → ∀ z ∈ ((T n j).map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
  sorry

end OMA.S_mo_462360
