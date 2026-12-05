import Mathlib

/-!
# sub-group-schemes of order $p$

Source: https://mathoverflow.net/questions/253915 (Aurel, 4 November 2016)
Credit: @sobrien032

Let $p$ be a prime.

Let $G$ be an abelian finite flat group scheme, over a Noetherian base, that is annihilated by $p$.
Let $X$ be a closed subscheme of $G$ that is flat of rank $p$, and that is stable under
$\mathbb{Z}/p\mathbb{Z}\subset \mathrm{End}(G)$. Is it true that $X$ must be a
sub-group-scheme of $G$?

`main` states the affirmative answer.

Conventions:
* The base `S` is any Noetherian scheme. A commutative group scheme over it is a
  `CommGrpObj` in `Over S`. The hypotheses of finiteness and flatness refer to the
  structure morphisms to `S`.
* The subscheme is represented by a closed immersion `i : X ⟶ G` over `S`. The
  structure morphism of `X` is finite because closed immersions are finite and
  finite morphisms compose. Its rank is `X.hom.finrank s` at each point `s : S`.
* The hom-sets into `G` use pointwise multiplication given by its commutative group
  law. Thus `(𝟙 G) ^ p = 1` says the multiplication-by-`p` endomorphism is the
  constant identity section. The scalar action uses every representative `m : Fin p`,
  including zero. Stability means that `i ^ m.val` factors through `i` over `S`,
  as an equality of scheme morphisms.
* Being a subgroup scheme means that `X` admits a commutative group structure over
  `S` with inclusion a homomorphism. A monoid homomorphism between group objects
  preserves inverses as well.
* The initial observation about ordinary groups and the remark about the size
  hypothesis are background. The question asks about the group scheme assertion.
-/

namespace OMA.S_mo_253915

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe w

/-- Scalar stability of a closed rank-`p` subscheme implies it is a subgroup scheme. -/
theorem main : ∀ (p : ℕ), p.Prime →
    ∀ (S : Scheme.{w}) [IsNoetherian S] (G : Over S) [CommGrpObj G]
      [IsFinite G.hom] [Flat G.hom] (X : Over S) [Flat X.hom] (i : X ⟶ G)
      [IsClosedImmersion i.left],
      (∀ s : S, X.hom.finrank s = p) →
      (𝟙 G) ^ p = 1 →
      (∀ m : Fin p, ∃ j : X ⟶ X, j ≫ i = i ^ m.val) →
      ∃ hX : CommGrpObj X, letI := hX; IsMonHom i := by
  sorry

end OMA.S_mo_253915
