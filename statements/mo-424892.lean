import Mathlib

/-! Gluing genus 0 Bessel curves to get a genus 1 curve, via the smoothing
of X Z = 0 to X Z = t² with w² = X + Z + b.
https://mathoverflow.net/questions/424892 -/
namespace OMA.S_mo_424892

def fiber (t b X Z w : ℂ) : Prop := X * Z = t^2 ∧ w^2 = X + Z + b

noncomputable def model (t b : ℂ) : WeierstrassCurve ℂ := ⟨0,b,0,t^2,0⟩

theorem main : ∀ b : ℂ,
    (∀ X Z w, fiber 0 b X Z w ↔ (X = 0 ∧ w^2 = Z+b) ∨ (Z = 0 ∧ w^2 = X+b)) ∧
    (∀ s v : ℂ, s ≠ 0 → ((2*s*v)^2 = s+b ↔ v^2 = (s+b)/(4*s^2))) ∧
    ∀ t : ℂ, t ≠ 0 →
    (∀ x y : ℂ, x ≠ 0 → (fiber t b (t*x) (t/x) (x*y) ↔ y^2 = t/x^3 + b/x^2 + t/x)) ∧
    (∀ X Z w, fiber t b X Z w → ∃ x y : ℂ, x ≠ 0 ∧ X = t*x ∧ Z = t/x ∧ w = x*y) ∧
    (∀ x y : ℂ, x ≠ 0 → (y^2 = t/x^3 + b/x^2 + t/x ↔ (model t b).toAffine.Equation (t/x) (t*y))) ∧
    ((model t b).IsElliptic ↔ b^2 ≠ 4*t^2) := by sorry

end OMA.S_mo_424892
