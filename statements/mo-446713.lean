import Mathlib

/-!
# Automorphisms of matrix algebras and Picard group

Source: https://mathoverflow.net/questions/446713
Credit: @lucataco

The question (asked by GreginGre): `R` is a commutative ring with `1`, `n ≥ 1` is an integer,
`(e_1, ..., e_n)` is a fixed basis of `R^n` and `e_ij` is the elementary endomorphism of `R^n`
with `e_ij(e_k) = δ_jk e_i`. Let `P_n(R)` be the subgroup of the Picard group of `R` formed by
the isomorphism classes of `R`-modules `M` with `M^n ≃ R^n` (the group law is induced by the
tensor product). If `M` is such a module, fix an isomorphism `φ : M^n → R^n`, let
`ι_i : M → M^n` be the inclusion of the `i`-th summand and `π_j : M^n → M` the `j`-th
projection; there is a unique `R`-algebra automorphism `θ_M` of `End(R^n)` such that
`θ_M(e_ij) = φ ∘ ι_i ∘ π_j ∘ φ⁻¹` for all `i, j`. The asker can show that the class of `θ_M`
modulo inner automorphisms depends neither on `φ` nor on the choice of `M` in its isomorphism
class, which gives a map `α : P_n(R) → Out(End(R^n))`, `[M] ↦ [θ_M]`, and that `α` is bijective.
The question: `I would like to prove that α is a group morphism`.

Status on the page: no answer and no comment.

What `main` states: `α` is multiplicative. With `R^n` the module `Fin n → R` and its standard
basis (any basis is carried to it by an automorphism of `R^n`), let `M` and `N` be `R`-modules
with isomorphisms `φ : M^n ≃ R^n`, `ψ : N^n ≃ R^n`, and let `χ : (M ⊗ N)^n ≃ R^n` be an
isomorphism for the product class `[M][N] = [M ⊗ N]`. If `θM`, `θN`, `θMN` are `R`-algebra
automorphisms of `End(R^n)` that satisfy the defining property of `θ_M`, `θ_N`, `θ_{M ⊗ N}`
with respect to `φ`, `ψ`, `χ` (`IsTheta`), then `θMN` and `θM ∘ θN` differ by an inner
automorphism: there is a unit `u` of `End(R^n)` with `θMN a = u * θM (θN a) * u⁻¹` for all `a`.
This is the equality `α([M][N]) = α([M]) α([N])` in `Out(End(R^n))`, the group of `R`-algebra
automorphisms modulo the inner ones.

Not stated here: the facts the asker already has (existence and uniqueness of `θ_M`, that `α`
is well defined and bijective) and the side question about the relation between the module
`M_θ` and the module `S_θ` of Isaacs.
-/

namespace OMA.S_mo_446713

open TensorProduct

universe u v w

/-- The elementary endomorphism `e_ij` of `R^n`: it sends `e_j` to `e_i` and the other basis
vectors to `0`. -/
def elem (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) : Module.End R (Fin n → R) :=
  LinearMap.single R (fun _ : Fin n => R) i ∘ₗ LinearMap.proj j

/-- The endomorphism `ι_i ∘ π_j` of `M^n`. -/
def elemOn (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M]
    (i j : Fin n) : Module.End R (Fin n → M) :=
  LinearMap.single R (fun _ : Fin n => M) i ∘ₗ LinearMap.proj j

/-- `θ` has the defining property of the automorphism `θ_M` attached to the module `M` and
the isomorphism `φ : M^n ≃ R^n`: `θ(e_ij) = φ ∘ ι_i ∘ π_j ∘ φ⁻¹` for all `i, j`. -/
def IsTheta (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M]
    (φ : (Fin n → M) ≃ₗ[R] (Fin n → R))
    (θ : Module.End R (Fin n → R) ≃ₐ[R] Module.End R (Fin n → R)) : Prop :=
  ∀ i j : Fin n,
    θ (elem R n i j) = φ.toLinearMap ∘ₗ elemOn R n M i j ∘ₗ φ.symm.toLinearMap

theorem main : ∀ (R : Type u) [CommRing R] (n : ℕ), 1 ≤ n →
    ∀ (M : Type v) [AddCommGroup M] [Module R M] (N : Type w) [AddCommGroup N] [Module R N]
      (φ : (Fin n → M) ≃ₗ[R] (Fin n → R)) (ψ : (Fin n → N) ≃ₗ[R] (Fin n → R))
      (χ : (Fin n → M ⊗[R] N) ≃ₗ[R] (Fin n → R))
      (θM θN θMN : Module.End R (Fin n → R) ≃ₐ[R] Module.End R (Fin n → R)),
      IsTheta R n M φ θM → IsTheta R n N ψ θN → IsTheta R n (M ⊗[R] N) χ θMN →
      ∃ u : (Module.End R (Fin n → R))ˣ,
        ∀ a : Module.End R (Fin n → R),
          θMN a = (u : Module.End R (Fin n → R)) * θM (θN a) *
            ((u⁻¹ : (Module.End R (Fin n → R))ˣ) : Module.End R (Fin n → R)) := by
  sorry

end OMA.S_mo_446713
