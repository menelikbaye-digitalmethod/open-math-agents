import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Atoms
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Fac-prime modules versus local modules over representation-finite algebras

Source: https://mathoverflow.net/questions/509079 (H. E., 14 March 2026).

For a finite-dimensional algebra `A` over a field `k` and a finitely generated indecomposable
left `A`-module `M`, the question asks whether the following two conditions are equivalent:
1. `M` is Fac-prime: whenever `M ∈ Fac(X₁ ⊕ X₂)` for `A`-modules `X₁, X₂`, either
   `M ∈ Fac X₁` or `M ∈ Fac X₂`, where `M ∈ Fac X` means there exists `n ≥ 1` and a
   surjection `X^⊕n ↠ M`.
2. `M` is local: `M` has a unique maximal proper `A`-submodule.

As noted in the source, local modules are always Fac-prime (`(2) ⇒ (1)` holds universally),
so the question explicitly summarizes its target as:
"Equivalently: if `A` is representation-finite and `M` is indecomposable and Fac-prime, must `M`
be local?"

`theorem main` formalizes this verbatim implication: `IsRepFinite A` uses finitely many
isomorphism classes of finitely generated indecomposable left `A`-modules (indexed by `Fin m`),
`IsIndecomposable A M` includes `Nontrivial M`, `InFac A X M` requires `1 ≤ n`, `IsFacPrime A M`
quantifies over all `A`-modules `X₁, X₂`, and `IsLocalModule A M` expresses uniqueness of a
coatom in `Submodule A M`. The open-ended request for references is excluded.
-/

namespace OMA.S_mo_509079

/-- `M ∈ Fac X`: there exists `n ≥ 1` and a surjective `A`-linear map `(Fin n → X) ↠ M`. -/
def InFac (A : Type) [Ring A]
    (X : Type) [AddCommGroup X] [Module A X]
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ f : (Fin n → X) →ₗ[A] M, Function.Surjective f

/-- `M` is Fac-prime: whenever `M ∈ Fac(X₁ × X₂)` for `A`-modules `X₁, X₂`,
either `M ∈ Fac X₁` or `M ∈ Fac X₂`. -/
def IsFacPrime (A : Type) [Ring A]
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (X₁ : Type) [AddCommGroup X₁] [Module A X₁]
    (X₂ : Type) [AddCommGroup X₂] [Module A X₂],
    InFac A (X₁ × X₂) M → InFac A X₁ M ∨ InFac A X₂ M

/-- `M` is an indecomposable `A`-module: `M` is nontrivial and admits no nontrivial
direct-sum decomposition `M = P ⊕ Q`. -/
def IsIndecomposable (A : Type) [Ring A]
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧
  ∀ P Q : Submodule A M, Disjoint P Q → P ⊔ Q = ⊤ → P = ⊥ ∨ Q = ⊥

/-- `A` is representation-finite: there are only finitely many isomorphism classes of
finitely generated indecomposable left `A`-modules. -/
def IsRepFinite (A : Type) [Ring A] : Prop :=
  ∃ (m : ℕ) (U : Fin m → Type)
    (_ : ∀ i, AddCommGroup (U i))
    (_ : ∀ i, Module A (U i))
    (_ : ∀ i, Module.Finite A (U i)),
    ∀ (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
      IsIndecomposable A N → ∃ i : Fin m, Nonempty (N ≃ₗ[A] U i)

/-- `M` is a local `A`-module: `M` has a unique maximal proper `A`-submodule. -/
def IsLocalModule (A : Type) [Ring A]
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃! S : Submodule A M, IsCoatom S

theorem main :
    ∀ (k : Type) [Field k]
      (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A],
      IsRepFinite A →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
        IsIndecomposable A M →
        IsFacPrime A M →
        IsLocalModule A M := by
  sorry

end OMA.S_mo_509079
