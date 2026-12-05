import Mathlib

/-!
# Extensions in a full subcategory

Source: https://mathoverflow.net/questions/393014
Credit: @xor2k

The question (MathOverflow 393014) reads, in full:
  Let $\mathcal{C}$ be an abelian category (feel free to put more adjectives here) and
  $\mathcal{D}$ a full abelian subcategory closed under kernels and cokernels.
  Then by definition for $A,B\in \mathcal{D}$,
  $\mathrm{Hom}_{\mathcal{D}}(A,B)\simeq \mathrm{Hom}_{\mathcal{C}}(A,B)$.
  Moreover, since the subcategory is full, an extension $0\to B\to X\to A\to 0$ with
  $X\in \mathcal{D}$ splits in $\mathcal{D}$ if and only if it splits in $\mathcal{C}$, so we have
  that $$\mathrm{Ext}^1_{\mathcal{D}}(A,B)\subseteq \mathrm{Ext}^1_{\mathcal{C}}(A,B).$$
  Can we somehow argue this way and conclude that
  $\mathrm{Ext}^i_{\mathcal{D}}(A,B)\subseteq \mathrm{Ext}^i_{\mathcal{C}}(A,B)$ for all $i$?

What is stated: the claim of the last sentence, for every abelian category `C`, every full
abelian subcategory `D` closed under kernels and cokernels, all objects `A`, `B` of `D` and all
natural numbers `i`: the natural map from `Ext^i` computed in `D` to `Ext^i` computed in `C` is
injective. The claim is FALSE (it fails for `i = 2`), so the proof file is a disproof. The
statements about `Hom` and `Ext^1` are premises that the asker already proves and are not stated.

Reading choices.
* The subcategory `D` is given by a property `P` of the objects of `C` (`ObjectProperty C`);
  `D` is `P.FullSubcategory`, the full subcategory of the objects that satisfy `P`, and
  `P.ι : P.FullSubcategory ⥤ C` is the inclusion.
* Full abelian subcategory closed under kernels and cokernels: `P` contains a zero object, is
  closed under finite products (so under finite direct sums), under kernels and under cokernels
  of morphisms between objects of `P`. These are exactly the hypotheses of the instance of
  Mathlib (file CategoryTheory/Abelian/Subcategory) that makes `P.FullSubcategory` an abelian
  category, with kernels, cokernels and sums computed in `C`. Closed under kernels in the sense
  of Mathlib means that every kernel in `C` of such a morphism satisfies `P`; hence `P` is closed
  under isomorphisms. Closure under extensions is NOT assumed, as in the question (the asker
  only claims an inclusion for `Ext^1`, not an equality).
* The hypotheses `PreservesFiniteLimits P.ι` and `PreservesFiniteColimits P.ι` (the inclusion is
  exact) follow from the closure hypotheses; they appear as hypotheses only because Mathlib needs
  them as instances to define the map on `Ext` and does not provide them as instances.
* `Ext` is `CategoryTheory.Abelian.Ext` of Mathlib (morphisms in the derived category from `A` to
  the shift of `B` by `i`), which agrees with the Yoneda `Ext` of the question.
* The inclusion sign of the question is read as: the natural map
  `Ext^i_D(A, B) → Ext^i_C(A, B)` induced by the inclusion functor
  (`CategoryTheory.Abelian.Ext.mapExactFunctor` of Mathlib; in degree 1 it sends the class of an
  extension in `D` to the class of the same extension in `C`) is injective.
* Universes: the objects of `C` form a type in `Type 1` and the morphisms between two objects a
  type in `Type` (as for `ModuleCat.{0} R` or the category of abelian groups); the `Ext` groups
  are taken in `Type 1`. The hypotheses `HasExt.{1}` say that the `Ext` groups fit in `Type 1`;
  for categories of this size they always hold (`CategoryTheory.HasExt.standard`).
  The universes are fixed so that a disproof can exhibit one concrete counterexample.

The counterexample of the proof file: `C` the category of abelian groups (`ModuleCat ℤ`), `D`
the abelian groups killed by `4` (the modules over the ring of integers modulo 4), `A = B` the
group of order two, `i = 2`. The group `Ext^2` vanishes in `C`, because abelian groups have
projective dimension at most one, and it does not vanish in `D`: the square of the class of
`0 → Z/2 → Z/4 → Z/2 → 0` is not zero there. So no injective map exists at all in this case.
-/

namespace OMA.S_mo_393014

open CategoryTheory Abelian Limits

/-- For every abelian category `C` and every full abelian subcategory `D` (given by a property
`P` of objects) closed under kernels and cokernels, and for all objects `A`, `B` of `D` and all
`i`, the natural map `Ext^i_D(A, B) → Ext^i_C(A, B)` is injective. -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Abelian C] (P : ObjectProperty C)
      [P.ContainsZero] [P.IsClosedUnderFiniteProducts]
      [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
      [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι]
      [HasExt.{1} C] [HasExt.{1} P.FullSubcategory]
      (A B : P.FullSubcategory) (i : ℕ),
      Function.Injective (fun e : Ext.{1} A B i => e.mapExactFunctor P.ι) := by
  sorry

end OMA.S_mo_393014
