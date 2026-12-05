import Mathlib

/-! # Limiting value of a normalized trace of random compressions
Source: https://mathoverflow.net/questions/449320 -/

namespace OMA.S_mo_449320

abbrev Rows (n : ℕ) := Fin (n + 1)
abbrev Cols (n : ℕ) := Fin (2 * (n + 1))

noncomputable def statistic {n : ℕ} (A B : Matrix (Cols n) (Cols n) ℝ)
    (F : Matrix (Rows n) (Cols n) ℝ) : ℝ :=
  (Matrix.trace ((F * A * F.transpose) * (F * B * F.transpose)⁻¹)) / (n + 1 : ℝ)

/-- The stated assumptions do not ensure a limit in either model. In fact at
aspect ratio 2, diagonal deterministic positive definite matrices can force
alternation for every full-row-rank input (hence also for orthonormal rows). -/
theorem main :
    ∃ A B : (n : ℕ) → Matrix (Cols n) (Cols n) ℝ,
      (∀ n, (A n).PosDef ∧ (B n).PosDef ∧
        (∀ i j, i ≠ j → A n i j = 0 ∧ B n i j = 0)) ∧
      (∀ n (F : Matrix (Rows n) (Cols n) ℝ), IsUnit (F * F.transpose).det →
        statistic (A n) (B n) F = if Even n then 1 else 2) ∧
      ¬ ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => if Even n then (1 : ℝ) else 2)
        Filter.atTop (nhds l) := by sorry

end OMA.S_mo_449320
