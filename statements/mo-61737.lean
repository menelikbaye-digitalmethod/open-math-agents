import Mathlib

namespace OMA.S_mo_61737

abbrev H := { z : ℂ // 0 < z.im }

noncomputable def rho (Y : ℝ) (z : H) : ℝ := Y / z.1.im

noncomputable def u (z : H) : ℝ := 1 / z.1.im

noncomputable def boundaryCurve (t : ℝ) : H :=
  if h : 0 < t then
    ⟨(⟨0, 1 / t⟩ : ℂ), by
      change 0 < (1 / t : ℝ)
      exact one_div_pos.mpr h⟩
  else
    ⟨Complex.I, by simp⟩

noncomputable def rhoExt (Y : ℝ) (t : ℝ) : ℝ :=
  if h : 0 < t then rho Y (boundaryCurve t) else Y * t

theorem main :
    ∀ Y : ℝ, 0 < Y →
      (∀ z : H, rho Y z = Y * u z) ∧
      (∀ t : ℝ, 0 < t → rhoExt Y t = rho Y (boundaryCurve t)) ∧
      (∀ t : ℝ, 0 < t → rhoExt Y t = Y * t) ∧
      HasDerivAt (rhoExt Y) Y 0 ∧
      Y ≠ 0 := by
  sorry

end OMA.S_mo_61737
