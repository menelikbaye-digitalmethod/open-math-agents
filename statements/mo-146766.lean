import Mathlib

/-!
# mo-146766: existence of a faithfully flat algebra with a cancellation property

Source: https://mathoverflow.net/questions/146766

Question. Let `X` be a nice (for example noetherian) scheme or algebraic stack. Is there a
(faithfully flat) quasi-coherent `O_X`-algebra `A` such that
1. `Spec_X(A)` is an affine scheme, and
2. every `M ∈ Qcoh(X)` with `Hom(N ⊗ A, M) = 0` for all `N ∈ Qcoh(X)` is zero?
The asker expects such an `A` to exist at least when `X` is Adams (has enough vector bundles).

Answer formalized: no. A counterexample is the noetherian algebraic stack `X = B𝔾_a` over a
field `k` of characteristic zero. It is Adams, since every representation of `𝔾_a` is the
union of its finite dimensional subrepresentations. For EVERY quasi-coherent `O_X`-algebra
`A` with `Spec_X(A)` affine (faithfully flat or not) property 2 fails, already for
`M = O_X`: we exhibit a nonzero `M` with `Hom(N ⊗ A, M) = 0` for every `N`.

Model of `Qcoh(B𝔾_a)` in characteristic zero (the classical equivalence between
representations of `𝔾_a` and locally nilpotent operators, `ρ(v) = Σ_n x^n/n! ⊗ D^n v`):
* an object is a `k`-vector space `V` with a locally nilpotent `k`-linear operator `D`;
* a morphism is a `k`-linear map commuting with the operators;
* the tensor product of `(N, D_N)` and `(M, D_M)` is `N ⊗[k] M` with the operator
  `D_N ⊗ 1 + 1 ⊗ D_M` (`tensorOp`), since `exp(x D_N) ⊗ exp(x D_M) = exp(x (D_N ⊗ 1 + 1 ⊗ D_M))`;
* the structure sheaf `O_X` is `k` with the operator `0`;
* a quasi-coherent `O_X`-algebra `A` is a commutative `k`-algebra `R` with a locally nilpotent
  `k`-derivation `D` (a `𝔾_a`-action on `Spec R`), and then `Spec_X(A) = [Spec R / 𝔾_a]`;
* `[Spec R / 𝔾_a]` is an affine scheme if and only if `D` has a slice, an `s ∈ R` with
  `D s = 1`. A slice gives `R = R^D[s]` with `D = ∂/∂s`, so the quotient is `Spec R^D`.
  Conversely, if the quotient is an affine scheme `Y`, then `Spec R → Y` is a `𝔾_a`-torsor
  over an affine scheme, hence trivial because `H^1(Y, O_Y) = 0`, and the fibre coordinate of
  a trivialisation is a slice.
-/

open TensorProduct

universe u v

namespace OMA.S_mo_146766

/-- A `k`-linear operator `D` on `V` is locally nilpotent: every vector is killed by some
power of `D`. -/
def LocNilp {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (D : V →ₗ[k] V) : Prop :=
  ∀ x : V, ∃ n : ℕ, (D ^ n) x = 0

/-- The operator `D_N ⊗ 1 + 1 ⊗ D_M` on `N ⊗[k] M`: the tensor product in `Qcoh(B𝔾_a)`. -/
noncomputable def tensorOp {k N M : Type*} [Field k] [AddCommGroup N] [Module k N]
    [AddCommGroup M] [Module k M] (DN : N →ₗ[k] N) (DM : M →ₗ[k] M) :
    N ⊗[k] M →ₗ[k] N ⊗[k] M :=
  TensorProduct.map DN LinearMap.id + TensorProduct.map LinearMap.id DM

/-- On `X = B𝔾_a` over a field `k` of characteristic zero, for every quasi-coherent
`O_X`-algebra `A = (R, D)` with `Spec_X(A)` affine (`D` locally nilpotent with a slice), there
is a nonzero object `(M, D_M)` of `Qcoh(X)` such that `Hom(N ⊗ A, M) = 0` for every object
`(N, D_N)`; so property 2 fails for every such `A`. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
    ∀ (R : Type u) [CommRing R] [Algebra k R] (D : Derivation k R R),
      LocNilp D.toLinearMap → (∃ s : R, D s = 1) →
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module k M) (DM : M →ₗ[k] M),
        LocNilp DM ∧ Nontrivial M ∧
        ∀ (N : Type v) [AddCommGroup N] [Module k N] (DN : N →ₗ[k] N), LocNilp DN →
          ∀ f : N ⊗[k] R →ₗ[k] M, f ∘ₗ tensorOp DN D.toLinearMap = DM ∘ₗ f → f = 0 := by
  sorry

end OMA.S_mo_146766
