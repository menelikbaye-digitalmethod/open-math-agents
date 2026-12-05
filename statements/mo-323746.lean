import Mathlib
/-! # Symplectic Chern class of holomorphic symplectic manifold
https://mathoverflow.net/questions/323746

Bundle formulation, allowing any complex rank-two bundle. Continuity of a
fiberwise tensor is expressed by evaluation on continuous parametrized vectors.
Vanishing of c₁ is represented by a nowhere-zero complex alternating form for
an induced compatible complex structure J.
-/
namespace OMA.S_mo_323746
abbrev Form (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V] [Algebra K ℂ] := V →ₗ[K] V →ₗ[K] ℂ

def Regular {B : Type} (V : B → Type) [TopologicalSpace (Sigma V)]
    (w : ∀ x, V x → V x → ℂ) : Prop :=
  ∀ (A : Type) [TopologicalSpace A] (p : A → B) (u v : ∀ a, V (p a)),
    Continuous (fun a => Sigma.mk (p a) (u a)) → Continuous (fun a => Sigma.mk (p a) (v a)) →
    Continuous (fun a => w (p a) (u a) (v a))

theorem main : ∀ (B : Type) (V : B → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, FiniteDimensional ℂ (V x)],
    (∀ x, Module.finrank ℂ (V x) = 2) → ∀ [TopologicalSpace (Sigma V)]
    (w : ∀ x, Form ℂ (V x)), (∀ x u, w x u u = 0) → (∀ x, ∃ u v, w x u v ≠ 0) →
    Regular V (fun x u v => w x u v) →
    ∀ (J : ∀ x, V x →ₗ[ℝ] V x), (∀ x u, J x (J x u) = -u) →
    (∀ x u, u ≠ 0 → 0 < (w x u (J x u)).re) →
    Continuous (fun z : Sigma V => Sigma.mk z.1 (J z.1 z.2)) →
    (∀ (A : Type) [TopologicalSpace A] (p : A → B) (u v : ∀ a, V (p a)),
      Continuous (fun a => Sigma.mk (p a) (u a)) → Continuous (fun a => Sigma.mk (p a) (v a)) →
      Continuous (fun a => Sigma.mk (p a) (u a - Complex.I • v a))) →
    ∃ d : ∀ x, Form ℝ (V x), Regular V (fun x u v => d x u v) ∧
      (∀ x u, d x u u = 0) ∧ (∀ x u v, d x (J x u) v = Complex.I * d x u v) ∧
      (∀ x, ∃ u v, d x u v ≠ 0) := by sorry
end OMA.S_mo_323746
