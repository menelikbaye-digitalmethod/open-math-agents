import OMAStatements.S_mo_209609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209609.main := by
  intro a b c d l r x _ hn
  dsimp only
  constructor
  · intro h y hy
    have H := (h y hy).inv (hn y hy)
    have he : -(a + b * x y + c * y + d * y / x y) / (x y)^2 =
        -(b * (x y)⁻¹) - (a + c*y)*((x y)⁻¹)^2 - d*y*((x y)⁻¹)^3 := by
      field_simp [hn y hy]; ring
    rw [he] at H
    exact H
  · intro h y hy
    have H := (h y hy).inv (inv_ne_zero (hn y hy))
    change HasDerivAt (fun t => ((x t)⁻¹)⁻¹)
      (- (-(b * (x y)⁻¹) - (a + c*y)*((x y)⁻¹)^2 - d*y*((x y)⁻¹)^3) / ((x y)⁻¹)^2) y at H
    simp only [inv_inv] at H
    have he : (- (-(b * (x y)⁻¹) - (a + c*y)*((x y)⁻¹)^2 - d*y*((x y)⁻¹)^3) / ((x y)⁻¹)^2) =
        a + b * x y + c * y + d * y / x y := by
      field_simp [hn y hy]; ring
    rwa [he] at H
