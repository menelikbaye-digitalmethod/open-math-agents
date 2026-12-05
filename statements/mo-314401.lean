import Mathlib

/-!
# Support of Matlis dual (MathOverflow 314401)

Source: https://mathoverflow.net/questions/314401 (asked 2018-11-02, tag ac.commutative-algebra).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

> Let $(A,m)$ be a commutative noetherian local ring, $E$ the injective hull of $A/m$, and $M$ a
> finitely generated $A$-module.
>
> What is the connection between the support of $M$ and the support of the Matlis dual
> $M^* = Hom_A(M,E)$? are they the same? do they have the same Krull dimension?

## How every notion is read

* `(A, m)`: `A : Type u` with `[CommRing A] [IsNoetherianRing A] [IsLocalRing A]`,
  `m = IsLocalRing.maximalIdeal A`; the point `m ∈ Spec A` is `IsLocalRing.closedPoint A`.
* `A/m` is `IsLocalRing.ResidueField A`, viewed as an `A`-module.
* "`E` the injective hull of `A/m`": Mathlib has no injective hull, so we use its standard
  characterisation (an injective module that is an essential extension of `A/m`): we are given
  an `A`-linear `ι : A/m →ₗ[A] E` such that `E` is an injective `A`-module (`Module.Injective`),
  `ι` is injective, and `ι` is essential: every nonzero submodule of `E` meets `range ι`
  nontrivially (`IsInjectiveHullOfResidueField`). This determines `E` up to isomorphism
  over `A/m`. All three types live in one universe `u` (as `Module.Injective` requires).
* `M`: `[AddCommGroup M] [Module A M] [Module.Finite A M]`.
* `M^* = Hom_A(M,E)` is `M →ₗ[A] E`, with its natural `A`-module structure.
* "support" is `Module.support A _ ⊆ PrimeSpectrum A` (primes `p` with `X_p ≠ 0`).
* "Krull dimension" of a module is `Module.supportDim A _ = Order.krullDim (Module.support A _)`
  (valued in `WithBot ℕ∞`, equal to `⊥` for the zero module).

## The answer that is formalised (all three questions at once)

1. `Supp(M^*) = {m}` if `M ≠ 0`, and `Supp(M^*) = ∅` if `M = 0`.
2. `Supp(M^*) = Supp(M)` holds **if and only if** `Supp(M) ⊆ {m}` (i.e. `M` has finite length);
   so in general the answer is "no" (e.g. `M = A` whenever `dim A > 0`).
3. `dim M^* = dim M` holds **if and only if** `dim M ≤ 0`; so again "no" in general.
-/

universe u

namespace OMA.S_mo_314401

open IsLocalRing

/-- `ι : A/m →ₗ[A] E` exhibits `E` as an injective hull of the residue field `A/m`:
`E` is injective and `ι` is an injective essential extension. -/
def IsInjectiveHullOfResidueField {A : Type u} [CommRing A] [IsLocalRing A]
    {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E) : Prop :=
  Module.Injective A E ∧ Function.Injective ι ∧
    ∀ N : Submodule A E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥

theorem main :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E),
      IsInjectiveHullOfResidueField ι →
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
        (Nontrivial M → Module.support A (M →ₗ[A] E) = {closedPoint A}) ∧
        (Subsingleton M → Module.support A (M →ₗ[A] E) = ∅) ∧
        (Module.support A (M →ₗ[A] E) = Module.support A M ↔
          Module.support A M ⊆ {closedPoint A}) ∧
        (Module.supportDim A (M →ₗ[A] E) = Module.supportDim A M ↔
          Module.supportDim A M ≤ 0) := by
  sorry

end OMA.S_mo_314401
