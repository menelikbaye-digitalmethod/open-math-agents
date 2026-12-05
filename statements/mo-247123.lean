import Mathlib
/-! # Function expansion in high partition Jack polynomials?
https://mathoverflow.net/questions/247123

Use monic normalization. In two variables the dominated partitions of the same
weight as (k,k) have first part at most k. Thus on this particular shape the
unitriangular monomial condition alone characterizes the Jack polynomial;
there is no need for the orthogonality condition that selects the other shapes.
-/
namespace OMA.S_mo_247123

/-- The unitriangular monomial characterization restricted to rectangular shapes.
The lower partition is (a,2*k-a), written with its larger part first. -/
def RectJack (α : ℝ) (k : ℕ) (p : ℝ → ℝ → ℝ) : Prop :=
  0 < α ∧ ∃ c : ℕ → ℝ, ∀ u v, p u v = u^k*v^k +
    ∑ a ∈ (Finset.range k).filter (fun a => 2*k-a ≤ a),
      c a * (u^a*v^(2*k-a) + u^(2*k-a)*v^a)

theorem main : ∀ α : ℝ, 0 < α → ∃ P Q : ℕ → ℝ → ℝ → ℝ,
  (∀ k, RectJack α k (P k) ∧ RectJack α⁻¹ k (Q k)) ∧
  (∀ k R, RectJack α k R → R = P k) ∧
  ∀ x₁ x₂ y₁ y₂ : ℝ, 0 < |x₁*x₂*y₁*y₂| → |x₁*x₂*y₁*y₂| < 1 →
    HasSum (fun k => P k x₁ x₂ * Q k y₁ y₂) (1-x₁*x₂*y₁*y₂)⁻¹ ∧
    ∀ k : ℕ, P k x₁ x₂ * Q k y₁ y₂ ≠ 0 := by sorry
end OMA.S_mo_247123
