import Mathlib
/-! Free topological products of semigroups. https://mathoverflow.net/questions/128507 -/
namespace OMA.S_mo_128507
theorem main : ∀ (A B : Type) [Semigroup A] [TopologicalSpace A] [ContinuousMul A] [Semigroup B] [TopologicalSpace B] [ContinuousMul B], ∃ (P : Type) (_ : Semigroup P) (_ : TopologicalSpace P) (_ : ContinuousMul P) (i : A →ₙ* P) (j : B →ₙ* P), Continuous i ∧ Continuous j ∧ ∀ (X : Type) [Semigroup X] [TopologicalSpace X] [ContinuousMul X] (f : A →ₙ* X) (g : B →ₙ* X), Continuous f → Continuous g → ∃! h : P →ₙ* X, Continuous h ∧ h.comp i = f ∧ h.comp j = g := by sorry
end OMA.S_mo_128507
