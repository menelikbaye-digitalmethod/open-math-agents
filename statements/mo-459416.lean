import Mathlib

/-!
# Trying to decode a module functor (MathOverflow 459416)

Source: https://mathoverflow.net/questions/459416 (asked by Ilk, 2023-11-29), quoting
Section 5.1 / Lemma 5.2 of H. Pasten, *Arithmetic derivatives through geometry of numbers*.

Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

> Let $A$ be a commutative unitary ring, let $R$ be a commutative monoid, and let
> $\alpha : R \to A$ be a morphism of monoids with $A$ taken as a multiplicative monoid.
> Given an $A$-module $U$, a $U$-valued $\alpha$-derivation on $A$ is a function
> $D : A \to U$ satisfying
> (Diff1) $R$-triviality: $D(\alpha(r)) = 0$ for all $r \in R$;
> (Diff2) Leibniz rule: $D(ab) = a\,D(b) + b\,D(a)$ for all $a, b \in A$.
> [...] For an $A$-module $U$, let
> $Der(A,\alpha)(U) = \{D : A \to U : (U,D) \in Ob(\Phi(A,\alpha))\}$.
> This is an $A$-module with the structure induced by $U$. Given $A$-modules $U$ and $V$
> and a morphism $f \in Hom_A(U, V)$, we define
> $Der(A,\alpha)(f) : Der(A,\alpha)(U) \to Der(A,\alpha)(V)$ by $Der(A,\alpha)(f)(D) = f \circ D$.
>
> **Lemma 5.2.** The rule $Der(A,\alpha)$ defines a functor $A\text{-}\mathbf{Mod} \to A\text{-}\mathbf{Mod}$.

## How the statement is read

* `A` is a commutative ring (`CommRing A`), `R` a commutative monoid, `α : R →* A` a monoid
  hom into the multiplicative monoid of `A`; `A`-modules are objects of `ModuleCat.{u} A`.
* `IsAlphaDer α D` is exactly (Diff1) ∧ (Diff2) for `D : A → U`.
* "`Der(A,α)(U)` is an `A`-module with the structure induced by `U`" is read as: it is an
  `A`-submodule of the pointwise `A`-module `A → U`; we express this by asking for an
  injective `A`-linear map `ι U : F.obj U →ₗ[A] (A → U)` whose range is exactly the set of
  `U`-valued `α`-derivations (so `F.obj U ≅ Der(A,α)(U)` with the induced structure).
* "`Der(A,α)(f)(D) = f ∘ D`" is the naturality condition `ι V (F.map f x) = f ∘ ι U x`.
* "defines a functor `A-Mod → A-Mod`" is the existence of `F : ModuleCat A ⥤ ModuleCat A`
  (the functor laws `map_id`, `map_comp` are part of the data of a `Functor`).
-/

namespace OMA.S_mo_459416

open CategoryTheory

universe u v

/-- `D : A → U` is a `U`-valued `α`-derivation on `A`: (Diff1) `D (α r) = 0` for all `r`,
and (Diff2) the Leibniz rule `D (a * b) = a • D b + b • D a`. -/
def IsAlphaDer {A : Type u} [CommRing A] {R : Type v} [CommMonoid R] (α : R →* A)
    {U : Type u} [AddCommGroup U] [Module A U] (D : A → U) : Prop :=
  (∀ r : R, D (α r) = 0) ∧ ∀ a b : A, D (a * b) = a • D b + b • D a

/-- Pasten, Lemma 5.2: `Der(A,α)` is a functor `A-Mod ⥤ A-Mod`, with `Der(A,α)(U)` the
`A`-submodule of `A → U` consisting of `α`-derivations and `Der(A,α)(f)(D) = f ∘ D`. -/
theorem main : ∀ (A : Type u) [CommRing A] (R : Type v) [CommMonoid R] (α : R →* A),
    ∃ (F : ModuleCat.{u} A ⥤ ModuleCat.{u} A)
      (ι : ∀ U : ModuleCat.{u} A, F.obj U →ₗ[A] (A → U)),
      (∀ U : ModuleCat.{u} A, Function.Injective (ι U)) ∧
      (∀ U : ModuleCat.{u} A, Set.range (ι U) = {D : A → U | IsAlphaDer α D}) ∧
      (∀ (U V : ModuleCat.{u} A) (f : U ⟶ V) (x : F.obj U),
        ι V ((F.map f).hom x) = f.hom ∘ ι U x) := by
  sorry

end OMA.S_mo_459416
