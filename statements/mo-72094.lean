import Mathlib
/-! # Is the space of global Whittaker functions complete?
https://mathoverflow.net/questions/72094

Counterexample for ranks 2 and 1 over the rational adeles. Since N₁ is trivial, its quotient is the unit group itself. We allow all test weights, not only Whittaker functions. -/
namespace OMA.S_mo_72094
open MeasureTheory
abbrev A := NumberField.AdeleRing ℤ ℚ
abbrev G := Matrix.GeneralLinearGroup (Fin 2) A
noncomputable def unip (x : A) : G :=
  ⟨!![1,x;0,1], !![1,-x;0,1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
noncomputable def embed (a : Aˣ) : G :=
  ⟨!![(a:A),0;0,1], !![(↑a⁻¹:A),0;0,1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
theorem main : ∀ (ψ : A → ℂ), ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) →
  ∃ f : G → ℂ, (∀ x g, f (unip x * g) = ψ x * f g) ∧
    (∀ (_ : MeasurableSpace Aˣ) (μ : Measure Aˣ) (W : Aˣ → ℂ), (∫ a, f (embed a) * W a ∂μ) = 0) ∧ ∃ g, f g ≠ 0 := by sorry
end OMA.S_mo_72094
