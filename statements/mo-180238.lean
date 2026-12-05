import Mathlib

/-!
# Dimension of totally reflexive modules

Source: https://mathoverflow.net/questions/180238

Let `R` be a commutative Noetherian ring and `M` a finitely generated `R`-module with dual
`M* = Hom_R(M, R)`. `M` is totally reflexive (of G-dimension zero) if `Ext^i_R(M, R) = 0` and
`Ext^i_R(M*, R) = 0` for all `i > 0` and the canonical map `M → M**` is an isomorphism. Over a
Gorenstein local ring the totally reflexive modules are the maximal Cohen-Macaulay modules. The
answer below is yes when `R` is unmixed (comments on the post) and when `R` is quasi-Buchsbaum
(Divaani-Aazar, Mohammadi Aghjeh Mashhad, Tavanfar and Tousi, arXiv:1401.5716, Corollary 3.11);
the same paper lists the general case as open (Question 3.8).

Question: if `(R, 𝔪)` is a local ring and `M` is a nonzero totally reflexive `R`-module, is
`dim M = dim R`? `main` states yes. A disproof is a Noetherian local ring with a nonzero totally
reflexive module of smaller Krull dimension.

Formalization: `Ext` is Mathlib's `CategoryTheory.Abelian.Ext` in `ModuleCat R`, and vanishing is
`Subsingleton`. The canonical map `M → M**` is `Module.Dual.eval R M`. The Krull dimension of `M`
is `Module.supportDim R M`, the Krull dimension of its support, which equals the Krull dimension
of `R / Ann(M)` for finitely generated `M`; the dimension of `R` is `ringKrullDim R`. The module is
assumed nonzero, since the zero module is totally reflexive. Rings and modules range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_180238

open CategoryTheory

def IsTotallyReflexive (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) ∧
    (∀ i : ℕ, 0 < i →
      Subsingleton (Abelian.Ext (ModuleCat.of R (Module.Dual R M)) (ModuleCat.of R R) i)) ∧
    Function.Bijective (Module.Dual.eval R M)

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    IsTotallyReflexive R M → Module.supportDim R M = ringKrullDim R := by
  sorry

end OMA.S_mo_180238
