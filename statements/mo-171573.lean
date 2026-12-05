import Mathlib
/-! # Explicit description of algebraic hull
https://mathoverflow.net/questions/171573

In the representative-function model of the Tannaka dual, its coordinate ring consists of matrix coefficients. The spectrum is thus described by a translation criterion. The ambient group-function Hopf formulas are pointwise product, evaluation at zero, reflection, and addition of the two arguments; the last formula must land in the algebraic tensor product, not merely in all bivariate functions.
-/
namespace OMA.S_mo_171573
universe u
variable (k : Type u) [Field k]
def RepFun (f : ℤ → k) : Prop := ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (r : ℤ → V →ₗ[k] V) (v : V) (l : V →ₗ[k] k), r 0 = 1 ∧ (∀ a b, r (a+b) = (r a).comp (r b)) ∧ ∀ n, f n = l (r n v)
def ShiftFinite (f : ℤ → k) : Prop := ∃ W : Submodule k (ℤ → k), FiniteDimensional k W ∧ f ∈ W ∧ ∀ (g : ℤ → k), g ∈ W → ∀ a : ℤ, (fun n => g (n+a)) ∈ W
theorem main : (∀ f, RepFun k f ↔ ShiftFinite k f) ∧ (∃ A : Subalgebra k (ℤ → k), ∀ f, f ∈ A ↔ RepFun k f) ∧ (∀ f, RepFun k f → RepFun k (fun n => f (-n))) ∧ (∀ f, RepFun k f → ∃ (d : ℕ) (p q : Fin d → ℤ → k), (∀ i, RepFun k (p i) ∧ RepFun k (q i)) ∧ ∀ a b, f (a+b) = ∑ i, p i a * q i b) := by sorry
end OMA.S_mo_171573
