import Mathlib
/-! # Geometric interpretation of uniform convexity condition
https://mathoverflow.net/questions/458074 -/
namespace OMA.S_mo_458074
open Set
 theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hinf : ¬ FiniteDimensional ℝ X) (p : X → ℝ) (a b c q : ℝ),
    0 < a → 0 < b → 0 < c → 2 ≤ q →
    (∀ x, 0 ≤ p x) → (∀ x, a * p x ≤ ‖x‖ ∧ ‖x‖ ≤ b * p x) →
    (∀ (r : ℝ) x, 0 < r → p (r • x) = r * p x) →
    (∀ t : ℝ, 0 < t → t < 1 → ∀ x y, p x ≤ 1 → p y ≤ 1 → t ≤ p (x-y) →
      p ((1/2 : ℝ) • (x+y)) ^ q ≤ 1-c*t^q) →
    let K := {x | p x ≤ 1}; let H := closure (convexHull ℝ K);
    H = closure K ∧ ∀ t : ℝ, 0 < t → t < 1 → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ x ∈ H, ∀ y ∈ H, b*t < ‖x-y‖ → r⁻¹ • ((1/2 : ℝ) • (x+y)) ∈ H := by sorry
end OMA.S_mo_458074
