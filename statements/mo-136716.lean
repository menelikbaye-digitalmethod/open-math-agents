import Mathlib

/-!
# A distance-sum inequality for balanced points on the unit circle

Source: https://mathoverflow.net/questions/136716
Credit: @jarrettbranch

Let `A_1, …, A_n` be points on the unit circle centered at `O` with `OA_1 + ⋯ + OA_n = 0`, and
`S_1 = (1/n) Σ_{j=2}^n A_1A_j`, `S^* = (1/n^2) Σ_{1 ≤ i < j ≤ n} A_iA_j` (Euclidean distances).
*Can one prove that `S_1 + S^* ≤ 2`?* (The asker's numerical experiments suggest it.)

Conventions:
* The points are `z : Fin (n + 1) → ℂ` (`n + 1 ≥ 1` points), `‖z i‖ = 1`, `Σ z i = 0`, and `A_1` is
  `z 0`; the `j = 0` term `‖z 0 - z 0‖ = 0` may be included in `S_1`.
* `main` states the inequality.
-/

namespace OMA.S_mo_136716

/-- The inequality of mo-136716. -/
theorem main : ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), (∀ i, ‖z i‖ = 1) → ∑ i, z i = 0 →
    (∑ j, ‖z 0 - z j‖) / (n + 1) +
      (∑ i, ∑ j, if i < j then ‖z i - z j‖ else 0) / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  sorry

end OMA.S_mo_136716
