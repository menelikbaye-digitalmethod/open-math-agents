import Mathlib

/-!
# The congruence per[|j-k|]_{1<=j,k<=p} = -1/2 (mod p) with p an odd prime

Source: https://mathoverflow.net/questions/402745
Credit: @JeremyDevs

Question (MathOverflow 402745, Zhi-Wei Sun, 2021). For a matrix `[a_{j,k}]_{1 ≤ j,k ≤ n}` its
permanent is `∑_{τ ∈ S_n} ∏_j a_{j,τ(j)}`. Conjecture: for any odd prime `p`, we have
`per[|j-k|]_{1 ≤ j,k ≤ p} ≡ -1/2 (mod p)`. How to prove this congruence for each odd prime `p`?
(Verified for `p ≤ 23`; an answer at the source gives a proof by a cyclic group action.)

`main` states the congruence.

Conventions:
* The matrix is indexed by `Fin p` (the shift of indices does not change `|j - k|`), with integer
  entries, and `Matrix.permanent` is Mathlib's permanent.
* `per ≡ -1/2 (mod p)` is stated as `p ∣ 2 * per + 1`.
-/

namespace OMA.S_mo_402745

/-- For an odd prime `p`, the permanent of the `p × p` matrix `[|j-k|]` is `≡ -1/2 (mod p)`. -/
theorem main : ∀ p : ℕ, p.Prime → Odd p →
    (p : ℤ) ∣ 2 * Matrix.permanent
      (Matrix.of fun j k : Fin p => |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|) + 1 := by
  sorry

end OMA.S_mo_402745
