import Mathlib
/-! # Checking for nontrivial classes in de Rham cohomology with local coefficients
https://mathoverflow.net/questions/333899

A cochain-level formulation of the relevant de Rham argument: equivariant
linear maps model scalar and local-coefficient cochains, and contraction
by a parallel dual section is a retraction. -/
namespace OMA.S_mo_333899

def EquivCo {G A V : Type*} [Group G] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] [SMul G A] [SMul G V] (f : A →ₗ[ℝ] V) : Prop :=
  ∀ g : G, ∀ a, f (g • a) = g • f a

def ScalarCo (G : Type*) {A : Type*} [AddCommGroup A] [Module ℝ A] [SMul G A]
    (f : A →ₗ[ℝ] ℝ) : Prop := ∀ g : G, ∀ a, f (g • a) = f a

theorem main : ∀ {G A B C V : Type*} [Group G] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup V] [Module ℝ V] [DistribMulAction G A] [DistribMulAction G B]
    [DistribMulAction G C] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (d : B →ₗ[ℝ] A) (e : C →ₗ[ℝ] B), EquivCo (G := G) d → EquivCo (G := G) e →
    d.comp e = 0 → ∀ (σ : V), (∀ g : G, g • σ = σ) →
    (∃ τ : V →ₗ[ℝ] ℝ, ScalarCo G τ ∧ τ σ = 1) →
    ∀ ω : B →ₗ[ℝ] ℝ, ScalarCo G ω → ω.comp e = 0 →
    let t := ω.smulRight σ
    EquivCo (G := G) t ∧ t.comp e = 0 ∧
      ((¬ ∃ h : A →ₗ[ℝ] V, EquivCo (G := G) h ∧ h.comp d = t) ↔
       (¬ ∃ h : A →ₗ[ℝ] ℝ, ScalarCo G h ∧ h.comp d = ω)) := by sorry
end OMA.S_mo_333899
