import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A determinant interpolation of the Jacobi symbol

Source: Eddy Ardonne, https://mathoverflow.net/questions/496006
Credit: @ijohanne

The cosine matrix uses the posted coefficient `2 / √n` on the off-diagonal
entries of row and column zero. With this coefficient the proposed bound
already fails at `n = 3`, `r = 1`: the two determinants are `-5/3` and `-1`.
-/

namespace OMA.S_mo_496006

/-- The cosine matrix has indices starting at zero. -/
noncomputable def cosineMatrix (n : ℕ) (r : ℝ) :
    Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1 / Real.sqrt n
    else 2 / Real.sqrt n * Real.cos (2 * i.val * j.val * r * Real.pi / n)

/-- In the sine matrix the source's indices are one more than the `Fin` indices. -/
noncomputable def sineMatrix (n : ℕ) (r : ℝ) :
    Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) ℝ :=
  fun i j =>
    let k := i.val + 1
    let l := j.val + 1
    (-1 : ℝ) ^ (k + l + 1) * (2 / Real.sqrt n) * Real.sin (2 * k * l * r * Real.pi / n)

noncomputable def g (n : ℕ) (r : ℝ) : ℝ := (cosineMatrix n r).det * (sineMatrix n r).det

/-- Integer interpolation, the proposed global bound, and its signed equality cases. -/
theorem main :
    ∀ n : ℕ, 0 < n → Odd n →
      (∀ k : ℤ, g n k = (jacobiSym k n : ℝ)) ∧
      (∀ r : ℝ, |g n r| ≤ 1) ∧
      (∀ (r : ℝ) (s : ℤ), s = 1 ∨ s = -1 →
        (g n r = (s : ℝ) ↔ ∃ k : ℤ, r = (k : ℝ) ∧ jacobiSym k n = s)) := by
  sorry

end OMA.S_mo_496006
