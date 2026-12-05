import Mathlib
/-! # Periods for Irreducible Holomorphic Symplectic Manifolds
https://mathoverflow.net/questions/314357

Work on the shrunken path-connected base. In one smooth product chart the other chart is a continuous family of self-homeomorphisms. Only homotopy invariance and contravariant functoriality of complex cohomology are needed. A projective period is represented by its complex line.
-/
namespace OMA.S_mo_314357
structure Pullback (X : Type) [TopologicalSpace X] (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : C(X,X) → V →ₗ[ℂ] V
  ident : act (ContinuousMap.id X) = LinearMap.id
  comp : ∀ f g, act (f.comp g) = (act g).comp (act f)
  hom : ∀ f g, ContinuousMap.Homotopic f g → act f = act g

theorem main : ∀ (B X V : Type) [TopologicalSpace B] [PathConnectedSpace B] [TopologicalSpace X] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (h : Pullback X V) (a : B → X ≃ₜ X), Continuous (fun q : B × X => a q.1 q.2) → ∀ (o : B) (w : B → V), (∀ t, w t ≠ 0) → ∃ e : V ≃ₗ[ℂ] V, e.toLinearMap = h.act (ContinuousMap.mk (a o) (a o).continuous_toFun) ∧ (∀ t, Submodule.span ℂ {h.act (ContinuousMap.mk (a t) (a t).continuous_toFun) (w t)} = (Submodule.span ℂ {w t}).map e.toLinearMap) ∧ (a o = Homeomorph.refl X → e = LinearEquiv.refl ℂ V) := by sorry
end OMA.S_mo_314357
