import Mathlib

/-!
# Embedding an affine commutative FPPF group scheme into a smooth group scheme

Source: https://mathoverflow.net/questions/331737 (prochet, 2019-05-16; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “Can we embed $G$ into a smooth group scheme over $A$?” Here
$A$ is an arbitrary ring and $G$ is an affine commutative FPPF group scheme over
$A$. The claim is that there exists such a smooth group scheme over $A$ and an
embedding of $G$ into it over $A$.

Conventions: Rings are commutative unital rings, including the zero ring, represented
by `CommRingCat`. Group schemes over $A$ are group objects in `Over (Spec A)`,
with products given by fiber products over `Spec A`. The source is a `CommGrp`
and the target is a `Grp`. Affineness is `IsAffineHom` for the source structure
morphism. FPPF means flat, surjective and locally of finite presentation. Smoothness
is `Smooth` for the target structure morphism. An embedding is a group-scheme
homomorphism over the base whose underlying scheme morphism is an `IsClosedImmersion`.

Not stated here: The question comment's Zariski-local embedding result for finite
flat group schemes over noetherian bases into projective abelian schemes.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_331737

universe u

theorem main :
    ∀ (A : CommRingCat.{u}) (G : CommGrp (Over (Spec A))),
      ((IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
          LocallyOfFinitePresentation G.X.hom) →
        ∃ (H : Grp (Over (Spec A))) (i : G.toGrp ⟶ H),
          Smooth H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left) := by
  sorry

end OMA.S_mo_331737
