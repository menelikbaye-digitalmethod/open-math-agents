import Mathlib

/-!
# Discrete residual minimization in mixed form

Equations (14), (16), and (18)–(19) of Calo, Deng, Rojas and Romkes.
The trial space can also be a product of the field and flux spaces. The
chosen inner product on the test space is the Gram form. With the discrete
inf-sup condition (injectivity in finite dimensions), the mixed system has
a unique solution. Its trial component minimizes the dual residual norm,
and its auxiliary component represents the load minus the discrete action.

Source: https://arxiv.org/abs/1902.03772
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_1902_03772

def mixed {V W : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (B : V →ₗ[ℝ] StrongDual ℝ W) (load : StrongDual ℝ W)
    (u : V) (φ : W) : Prop :=
  (∀ w : W, inner ℝ φ w + B u w = load w) ∧ ∀ v : V, B v φ = 0

theorem main : ∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (B : V →ₗ[ℝ] StrongDual ℝ W) (load : StrongDual ℝ W), Function.Injective B →
    (∃! z : V × W, mixed B load z.1 z.2) ∧ ∀ (u : V) (φ : W),
      mixed B load u φ ↔
      (∀ v : V, ‖load - B u‖ ≤ ‖load - B v‖) ∧
        φ = (InnerProductSpace.toDual ℝ W).symm (load - B u) := by sorry

end OMA.S_arxiv_1902_03772
