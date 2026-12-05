import Mathlib

/-!
# Direct summands of restrictions to a maximal unipotent Lie subalgebra

Source: https://mathoverflow.net/questions/443843
Credit: @Aryan-Poonacha

Can I find a finite-dimensional $\mathfrak g$-module $M$ such that $N$ is a
direct summand of the underlying $\mathfrak n$-module of $M$?
Unipotence refers to nilpotence in the ambient adjoint representation.
A representation is written as a homomorphism to the Lie algebra of endomorphisms.
The inclusion and retraction are module maps for the unipotent subalgebra.
I leave out the subsequent infinite-dimensional question.

The question had no accepted answer on 2026-11-29. Qixian Zhao gave the negative
answer in comments on 2023-03-31 and Leonid Positselski confirmed it. Only the
Lean formalization is this submission's own. Here I use two copies of sl₂.
-/

namespace OMA.S_mo_443843

scoped instance endLie (V : Type) [AddCommGroup V] [Module ℂ V] : LieRing (Module.End ℂ V) :=
  LieRing.ofAssociativeRing

def Unipotent {g : Type} [LieRing g] [LieAlgebra ℂ g] (n : LieSubalgebra ℂ g) : Prop :=
  ∀ x : n, IsNilpotent (LieModule.toEnd ℂ g g (x : g))

theorem main : ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g],
    LieAlgebra.radical ℂ g = ⊥ → ∀ n : LieSubalgebra ℂ g, Maximal Unipotent n →
    ∀ (N : Type) [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
      (ρ : n →ₗ⁅ℂ⁆ Module.End ℂ N), (∀ x, IsNilpotent (ρ x)) →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : FiniteDimensional ℂ M)
      (σ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (j : N →ₗ[ℂ] M) (p : M →ₗ[ℂ] N),
      p.comp j = LinearMap.id ∧ ∀ x : n,
        (σ (x : g)).comp j = j.comp (ρ x) ∧ p.comp (σ (x : g)) = (ρ x).comp p := by
  sorry

end OMA.S_mo_443843
