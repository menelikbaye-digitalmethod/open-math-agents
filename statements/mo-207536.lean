import Mathlib

/-! # Discrete difference equations involving changes in both shift and scale
https://mathoverflow.net/questions/207536 -/
namespace OMA.S_mo_207536

noncomputable def ogf (f : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk f

theorem main : ∀ (x y : ℕ → ℂ), x 0 = 0 → y 0 = 0 →
    ((∀ n : ℕ, 0 < n → y n = x n + (if 2 ∣ n then y (n / 2) else 0) +
      (if 2 ∣ n - 1 then y ((n - 1) / 2) else 0)) ↔
    ogf y = ogf x + (1 + PowerSeries.X) * PowerSeries.expand 2 (by decide) (ogf y)) := by sorry

end OMA.S_mo_207536
