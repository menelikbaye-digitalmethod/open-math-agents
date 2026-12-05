import Mathlib
/-! # Are compatible Kähler forms joined by diffeomorphisms?
https://mathoverflow.net/questions/497308

We test the assertion on plane domains with coordinate `z = x + i y`. A two-form
is represented by its coefficient of `dx ∧ dy`; it is automatically closed and
of type (1,1), and is positive precisely for positive coefficient. Exactness
of the difference is written using the coordinate formula for `d(P dx + Q dy)`.
-/
namespace OMA.S_mo_497308
open Set
open scoped ContDiff
abbrev Plane := ℝ × ℝ

theorem main : ∀ (U : Set Plane), IsOpen U → IsConnected U →
  ∀ (a b : Plane → ℝ), ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U →
  (∀ z ∈ U, 0 < a z ∧ 0 < b z) →
  (∃ P Q : Plane → ℝ, ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ Q U ∧
    ∀ z ∈ U, b z - a z = fderiv ℝ Q z (1,0) - fderiv ℝ P z (0,1)) →
  ∃ F : ℝ × Plane → Plane, ContDiffOn ℝ ∞ F (Icc 0 1 ×ˢ U) ∧
    (∀ t ∈ Icc (0:ℝ) 1, BijOn (fun z => F (t,z)) U U ∧
      ∃ g : Plane → Plane, ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ U, g (F (t,z)) = z) ∧
        ∀ z ∈ U, F (t,g z) = z) ∧
    (∀ z ∈ U, F (0,z) = z) ∧
    ∀ z ∈ U, a (F (1,z)) * (fderiv ℝ (fun w => F (1,w)) z).det = b z := by sorry
end OMA.S_mo_497308
