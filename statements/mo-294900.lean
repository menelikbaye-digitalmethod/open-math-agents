import Mathlib

/-!
# A rank inequality

Source: https://mathoverflow.net/questions/294900
Credit: @JeremyDevs

Question (MathOverflow 294900, 2018). Suppose `M = (M_jk)` is a `d × d` block matrix such that
`M_jk = ∑_{i=1}^r (A_i)_jk B_i` for some `A_i ∈ M_d(ℂ)`, `B_i ∈ M_n(ℂ)` and `d, n, r > 2`. Let
`M^□` be the block matrix with blocks `M_jk^T = ∑_{i=1}^r (A_i)_jk B_i^T`. Is the inequality
`rank(M^□) / rank(M) ≤ r` true? (For `r = 1, 2` the statement is true.)

`main` states the inequality.

Conventions:
* The block matrix with blocks `∑_i (A_i)_jk B_i` is the sum of Kronecker products
  `∑ i, A i ⊗ₖ B i` (a matrix indexed by `Fin d × Fin n`), and `M^□` is `∑ i, A i ⊗ₖ (B i)ᵀ`.
* The inequality is stated multiplied out, `rank(M^□) ≤ r * rank(M)`, which also covers
  `M = 0`.
-/

namespace OMA.S_mo_294900

open Kronecker in
/-- If `M = ∑_{i=1}^r A_i ⊗ B_i`, then the blockwise transpose `∑_{i=1}^r A_i ⊗ B_i^T` has rank
at most `r * rank(M)`. -/
theorem main : ∀ (d n r : ℕ), 2 < d → 2 < n → 2 < r →
    ∀ (A : Fin r → Matrix (Fin d) (Fin d) ℂ) (B : Fin r → Matrix (Fin n) (Fin n) ℂ),
    (∑ i, A i ⊗ₖ (B i).transpose).rank ≤ r * (∑ i, A i ⊗ₖ B i).rank := by
  sorry

end OMA.S_mo_294900
