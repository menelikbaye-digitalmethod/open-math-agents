import Mathlib

/-!
# Intersections of translated graphs of smooth functions

A translate intersects twice exactly when the graphs have chords with the same horizontal and vertical increments. Disjoint ranges of interior derivatives suffice by the mean value theorem.

Source: https://mathoverflow.net/questions/238997
Credit: @marcusbuffett
-/

namespace OMA.S_mo_238997

open Set

def uniqueInter (f g : ℝ → ℝ) (I J : Set ℝ) : Prop :=
  ∀ h k x y : ℝ, x < y → x ∈ I → y ∈ I → x+h ∈ J → y+h ∈ J →
    f x + k = g (x+h) → f y + k ≠ g (y+h)

theorem main : ∀ (f g : ℝ → ℝ) (a b c d : ℝ),
    (uniqueInter f g (Icc a b) (Icc c d) ↔
      ∀ x y u v : ℝ, x ∈ Icc a b → y ∈ Icc a b → u ∈ Icc c d → v ∈ Icc c d →
        x < y → y-x = v-u → f y - f x ≠ g v - g u) ∧
    (ContinuousOn f (Icc a b) → ContinuousOn g (Icc c d) →
      DifferentiableOn ℝ f (Ioo a b) → DifferentiableOn ℝ g (Ioo c d) →
      Disjoint (deriv f '' Ioo a b) (deriv g '' Ioo c d) →
      uniqueInter f g (Icc a b) (Icc c d)) := by sorry

end OMA.S_mo_238997
