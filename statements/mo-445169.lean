import Mathlib

/-!
# Pseudo-homeomorphisms of the split real plane

Source: https://mathoverflow.net/questions/445169

In null coordinates the split quadratic form is `(x,y) ↦ x*y`.
Both directions of pseudo-continuity characterize coordinatewise
bijections, possibly followed by exchange of the two coordinates,
whose radial difference ratios are bounded above and away from zero
at each center (the constants can depend on the center).
-/
namespace OMA.S_mo_445169

abbrev Plane := ℝ × ℝ

def pd (p q : Plane) : ℝ := |(p.1 - q.1) * (p.2 - q.2)|

def PCont (f : Plane → Plane) : Prop :=
  ∀ p ε, 0 < ε → ∃ δ > 0, ∀ q, pd p q < δ → pd (f p) (f q) < ε

def Radial (g : ℝ → ℝ) : Prop :=
  ∀ x, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ y, c * |x-y| ≤ |g x-g y| ∧ |g x-g y| ≤ C * |x-y|

theorem main : ∀ f : Plane ≃ Plane,
    (PCont f ∧ PCont f.symm) ↔
    ∃ g h : ℝ ≃ ℝ, Radial g ∧ Radial h ∧
      ((∀ p : Plane, f p = (g p.1, h p.2)) ∨
       (∀ p : Plane, f p = (h p.2, g p.1))) := by
  sorry

end OMA.S_mo_445169
