import Mathlib

/-! # Quasi-isogeny corresponding to the Frobenius image
https://mathoverflow.net/questions/500441

Abstract covariant Dieudonné dictionary: `G` indexes groups, `A Y` is their
module, and `D` acts on group morphisms. A morphism represents a lattice
in the target when its module map is that lattice's inclusion up to source
isomorphism. `Xp` is the relative Frobenius twist, with canonical bijective
σ-semilinear base change `t` (x ↦ x ⊗ 1). The dictionary for relative
Verschiebung is given on these generators. `R` specializes to W(k) and
`σ, τ` are Witt Frobenius and its inverse.
-/
namespace OMA.S_mo_500441

def Represents {R U M : Type*} [CommRing R] [AddCommGroup U] [AddCommGroup M]
    [Module R U] [Module R M] (d : U →ₗ[R] M) (L : Submodule R M) : Prop :=
  ∃ e : U ≃ₗ[R] L, ∀ u, (e u : M) = d u

theorem main : ∀ {R G : Type*} [CommRing R] (σ τ : R →+* R)
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] [RingHomSurjective σ] (p : ℕ)
    (Hom : G → G → Type*) (A : G → Type*) [∀ Y, AddCommGroup (A Y)]
    [∀ Y, Module R (A Y)] (D : ∀ {Y Z}, Hom Y Z → (A Y →ₗ[R] A Z))
    (X Xp : G) (versch : Hom Xp X) (t : A X ≃ₛₗ[σ] A Xp)
    (F : A X →ₛₗ[σ] A X) (V : A X →ₛₗ[τ] A X),
    (∀ x, V (F x) = p • x) → (∀ x, F (V x) = p • x) →
    Function.Injective (fun x : A X => p • x) →
    (∀ x, D versch (t x) = F x) →
    (∀ x ∈ F.range, F x ∈ F.range ∧ V x ∈ F.range) ∧
    Represents (D versch) F.range := by sorry

end OMA.S_mo_500441
