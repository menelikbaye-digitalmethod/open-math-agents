import Mathlib
/-! # Bottle-like Klein bottle
https://mathoverflow.net/questions/509337 -/
namespace OMA.S_mo_509337
open Real
abbrev V := ℝ × ℝ × ℝ
theorem main : ∃ F : ℝ → ℝ → V, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => F p.1 p.2) Set.univ ∧
 (∀ t v, F t (v + 2*Real.pi) = F t v) ∧ (∀ t v, F (t+Real.pi) (Real.pi-v) = F t v) ∧
 (∀ t v a b : ℝ, a • deriv (fun s => F s v) t + b • deriv (F t) v = 0 → a = 0 ∧ b = 0) ∧
 (∀ t, ∃ c e f : V, ∀ v, F t v = c + cos v • e + sin v • f) := by sorry
end OMA.S_mo_509337
