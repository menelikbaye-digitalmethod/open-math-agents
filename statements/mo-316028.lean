import Mathlib

/-!
# mo-316028 — Self-flat modules

Source: MathOverflow question 316028, "Self-flat modules" by Fred Rohrer (asked 2018-11-23),
https://mathoverflow.net/questions/316028 (question text CC BY-SA).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

Exact question (corrected first paragraph, as in the MO comments):

> Let $R$ be a commutative ring. Let $M$ and $N$ be $R$-modules. Then, $N$ is called $M$-flat if
> whenever $M'\to M$ is a monomorphism of $R$-modules, then the induced morphism
> $M'\otimes_RN\to M\otimes_RN$ is a monomorphism, too. [...]
> Let's call an $R$-module $M$ self-flat if it is $M$-flat [...]. It is readily checked that flat
> modules, injective modules, monogeneous modules, and semisimple modules are self-flat.
>
> **What are other classes of self-flat modules?**

How the notions are read:
* `R` is a commutative ring (`CommRing R`); modules are `Module R M` over an additive group.
* "`N` is `M`-flat" is `IsRelFlat R M N`: for every `R`-module `M'` and every injective
  `R`-linear `f : M' →ₗ[R] M`, the map `f.rTensor N : M' ⊗[R] N → M ⊗[R] N` (that is,
  `f ⊗ id_N`) is injective. `M'` ranges over all `R`-modules in the universe of `M`. Every
  monomorphism into `M` is isomorphic to the inclusion of a submodule of `M`, and those submodules
  live in that universe, so nothing is lost.
* "self-flat" is `SelfFlat R M := IsRelFlat R M M`.

The question is open-ended ("what other classes?"). The theorem `main` gives a precise answer:
1. **(new class)** If `I` is an ideal of `R` and `M` is an `R ⧸ I`-module, viewed as an `R`-module
   through `R → R ⧸ I` (encoded by `[Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]`, so `I` kills
   `M`), and `M` is flat over `R ⧸ I`, then `M` is self-flat over `R`. This contains the flat
   modules (`I = 0`), the monogeneous (cyclic) modules `R ⧸ I`, every free or projective
   `R ⧸ I`-module, and every vector space over a residue field `R ⧸ 𝔪`.
2. **(near-converse)** If `M` is self-flat and `R` embeds `R`-linearly into `M`, then `M` is
   flat over `R`. Taking `I = Ann(M)` in part 1, this says that for faithful modules containing a
   copy of `R`, self-flat is the same as flat.
-/

open TensorProduct

namespace OMA.S_mo_316028

universe u v w

/-- `N` is `M`-flat: for every monomorphism `f : M' → M` of `R`-modules, the induced map
`f ⊗ id_N : M' ⊗[R] N → M ⊗[R] N` is a monomorphism. -/
def IsRelFlat (R : Type u) (M : Type v) (N : Type w) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] : Prop :=
  ∀ (M' : Type v) [AddCommGroup M'] [Module R M'] (f : M' →ₗ[R] M),
    Function.Injective f → Function.Injective (f.rTensor N)

/-- `M` is self-flat if it is `M`-flat. -/
def SelfFlat (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  IsRelFlat R M M

theorem main :
    (∀ (R : Type u) [CommRing R] (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
      [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M],
        Module.Flat (R ⧸ I) M → SelfFlat R M) ∧
    (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
        SelfFlat R M → (∃ φ : R →ₗ[R] M, Function.Injective φ) → Module.Flat R M) := by
  sorry

end OMA.S_mo_316028
