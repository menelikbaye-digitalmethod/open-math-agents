import Mathlib

/-!
# A norm ratio inequality

Source: https://mathoverflow.net/questions/57228

For `y, z ∈ (0, 1)^n` with `‖y‖_1 = ‖z‖_1 = 1` (`n ≥ 2`) and `1 < p < q`, we consider the
optimal constant `K_n` (depending on `n, p, q`) such that
`‖z‖_q / ‖z‖_p ≤ K_n * ‖z / y‖_∞ * (‖y‖_q / ‖y‖_p)`.
The optimal growth rate is `K_n = Θ(n^((p - 1) * (q - p) / (p^2 * (q - 1))))`, which equals
`Θ(n^(1 / 8))` in the original case `p = 2, q = 3`.
-/

namespace OMA.S_mo_57228

/-- The `ℓ^p` norm `(∑ i, |x i| ^ p) ^ (1 / p)` on `ℝ^n`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, |x i| ^ p) ^ (1 / p)

/-- The `ℓ^∞` norm `⨆ i, |x i|` on `ℝ^n`. -/
noncomputable def linfNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i, |x i|

/-- Coordinate-wise quotient `z / y` on `ℝ^n`. -/
noncomputable def coordDiv {n : ℕ} (z y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => z i / y i

/-- Vectors in `(0, 1)^n` with `‖x‖_1 = 1`. -/
def ValidVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i ∧ x i < 1) ∧ ∑ i, x i = 1

/-- For `1 < p < q` (in particular `p = 2, q = 3` where the exponent is `1 / 8`),
`K_n = Θ(n^((p - 1) * (q - p) / (p^2 * (q - 1))))`: the bound holds with
`K_n = n^α`, and up to a positive constant `c` independent of `n`, this growth rate is tight. -/
theorem main :
    ∀ p q : ℝ, 1 < p → p < q →
      (∀ (n : ℕ), 2 ≤ n → ∀ y z : Fin n → ℝ, ValidVec y → ValidVec z →
        lpNorm q z / lpNorm p z ≤
          (n : ℝ) ^ ((p - 1) * (q - p) / (p ^ 2 * (q - 1))) *
            linfNorm (coordDiv z y) * (lpNorm q y / lpNorm p y)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∃ y z : Fin n → ℝ, ValidVec y ∧ ValidVec z ∧
        c * (n : ℝ) ^ ((p - 1) * (q - p) / (p ^ 2 * (q - 1))) *
          linfNorm (coordDiv z y) * (lpNorm q y / lpNorm p y) ≤
          lpNorm q z / lpNorm p z) := by
  sorry

end OMA.S_mo_57228
