import Mathlib

/-!
# MathOverflow 346585

Source: https://mathoverflow.net/questions/346585

For `n` pairs `(x_i, y_i) ∈ [0,1]^2` let `A` be the arithmetic mean and `H` the harmonic
mean, `H(u, v) = 2uv/(u+v)`, extended by continuity (`H = 0` when `uv = 0`). The claim
(Opitz and Burst, 2019) is that
`sup (H(A_i x_i, A_i y_i) - A_i H(x_i, y_i))` equals `1/2` for even `n` and
`1/2 - 1/(2n^2)` for odd `n`. The supremum is attained, so it is stated as a greatest
element.
-/

namespace OMA.S_mo_346585

/-- The harmonic mean `2uv/(u+v)`; Lean's `x / 0 = 0` gives the continuous extension
`H(0,0) = 0` on `[0,1]^2` (and `H(u,0) = H(0,v) = 0` already holds). -/
noncomputable def H (u v : ℝ) : ℝ := 2 * u * v / (u + v)

/-- The arithmetic mean of `n` reals. -/
noncomputable def A {n : ℕ} (z : Fin n → ℝ) : ℝ := (∑ i, z i) / n

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsGreatest {t : ℝ | ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
        t = H (A x) (A y) - A (fun i => H (x i) (y i))}
      (if Even n then 1 / 2 else 1 / 2 - 1 / (2 * (n : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_346585
