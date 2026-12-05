import Mathlib

/-! # Approximating functions in H₀¹ by piecewise affine ones
https://mathoverflow.net/questions/37806

Test the proposed gluing on the unit-square tiling of the plane, even for smooth compactly supported input. Unit squares have area one, so the iterated integrals are the corresponding components of the mean gradient.
-/
namespace OMA.S_mo_37806
open scoped ContDiff
noncomputable def gx (u : ℝ × ℝ → ℝ) (i j : ℤ) : ℝ :=
  ∫ y in (j:ℝ)..((j:ℝ)+1), ∫ x in (i:ℝ)..((i:ℝ)+1), deriv (fun t => u (t,y)) x
noncomputable def gy (u : ℝ × ℝ → ℝ) (i j : ℤ) : ℝ :=
  ∫ x in (i:ℝ)..((i:ℝ)+1), ∫ y in (j:ℝ)..((j:ℝ)+1), deriv (fun t => u (x,t)) y

theorem main : ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∃ v : ℝ × ℝ → ℝ, Continuous v ∧ ∃ c : ℤ → ℤ → ℝ, ∀ (i j : ℤ) (x y : ℝ),
      x ∈ Set.Icc (i:ℝ) ((i:ℝ)+1) → y ∈ Set.Icc (j:ℝ) ((j:ℝ)+1) →
      v (x,y) = gx u i j * x + gy u i j * y + c i j := by sorry
end OMA.S_mo_37806
