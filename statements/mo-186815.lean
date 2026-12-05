import Mathlib
/-! # What function space does holomorphic functional calculus give us?
https://mathoverflow.net/questions/186815

The entire-plane case, with the calculus evaluated by the Taylor series. -/
namespace OMA.S_mo_186815
open scoped NNReal
noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
noncomputable def entireCalc {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (f : ℂ → ℂ) (x : A) : A := ∑' n, coeff f n • x ^ n

theorem main : ∀ (A : Type*) [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A] (F : A → A),
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ F = entireCalc f) ↔
    ∃ c : ℕ → ℂ, (∀ r : ℝ≥0, Summable (fun n => ‖c n‖ * (r : ℝ) ^ n)) ∧
      ∀ x : A, HasSum (fun n => c n • x ^ n) (F x) := by sorry
end OMA.S_mo_186815
