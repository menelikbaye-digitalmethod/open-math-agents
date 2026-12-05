import Mathlib

/-! Source: https://mathoverflow.net/questions/124540 -/

namespace OMA.S_mo_124540

open LinearMap
open scoped BigOperators

variable {K P E : Type} [Field K] {V : P → Type}
  [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)]

/-- The component for an arrow is the transported source vector minus the target vector. -/
def constraints (s t : E → P) (f : ∀ e, V (s e) →ₗ[K] V (t e)) :
    (∀ v, V v) →ₗ[K] (∀ e, V (t e)) :=
  LinearMap.pi fun e => f e ∘ₗ proj (s e) - proj (t e)

/-- The relation for an arrow identifies its source vector with the transported target vector. -/
def relations [Fintype E] [DecidableEq P] (s t : E → P)
    (f : ∀ e, V (s e) →ₗ[K] V (t e)) :
    (∀ e, V (s e)) →ₗ[K] (∀ v, V v) :=
  ∑ e, (single K V (s e) - single K V (t e) ∘ₗ f e) ∘ₗ proj e

/-- For a finite quiver representation, one block matrix gives its limit as a kernel and another gives its colimit as a cokernel. -/
theorem main : ∀ {K P E : Type} [Field K] [Fintype P] [Fintype E] [DecidableEq P]
      (V : P → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)]
      (s t : E → P) (f : ∀ e, V (s e) →ₗ[K] V (t e))
      (W : Type) [AddCommGroup W] [Module K W],
    (∀ a : ∀ v, W →ₗ[K] V v,
      (∀ e, f e ∘ₗ a (s e) = a (t e)) ↔
        ∃! u : W →ₗ[K] (constraints s t f).ker,
          ∀ v, proj v ∘ₗ (constraints s t f).ker.subtype ∘ₗ u = a v) ∧
    (∀ b : ∀ v, V v →ₗ[K] W,
      (∀ e, b (t e) ∘ₗ f e = b (s e)) ↔
        ∃! u : ((∀ v, V v) ⧸ (relations s t f).range) →ₗ[K] W,
          ∀ v, u ∘ₗ (relations s t f).range.mkQ ∘ₗ single K V v = b v) := by sorry

end OMA.S_mo_124540
