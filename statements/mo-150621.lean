import Mathlib

/-! # Smooth Hilbert structure on Frechet manifolds
Source: https://mathoverflow.net/questions/150621

Even on a separable infinite-dimensional Hilbert space, two global Hilbert
charts with the same underlying topology give different smooth maps. The
source has its standard chart and the target can have either displayed global
chart. Uniqueness up to diffeomorphism does not specify smoothness of a fixed map.
-/
namespace OMA.S_mo_150621
abbrev H := ℝ × (ℝ × lp (fun _ : ℕ => ℝ) 2)

theorem main : ∃ c₁ c₂ : H ≃ₜ H,
    ContDiff ℝ (⊤ : WithTop ENat) (fun x : H => c₁ x) ∧
    ¬ ContDiff ℝ (⊤ : WithTop ENat) (fun x : H => c₂ x) := by sorry
end OMA.S_mo_150621
