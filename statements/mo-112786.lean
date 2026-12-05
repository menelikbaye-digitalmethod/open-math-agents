import Mathlib

/-!
# MathOverflow 112786

Source: https://mathoverflow.net/questions/112786

Let `X` be a regular noetherian scheme of finite Krull dimension. Does
every sheaf of `𝒪_X`-modules (not necessarily quasi-coherent) have
finite injective dimension in the abelian category of all
`𝒪_X`-modules?

This is suggested by a remark on page 136 of Hartshorne's
"Residues and Duality", but the post asks for a reference and does
not settle the question. A comment recalls Serre's theorem that a
noetherian local ring is regular if and only if it has finite global
dimension; that treats modules over a local ring, not arbitrary
sheaves of `𝒪_X`-modules.

The post also asks whether every such sheaf has a finite resolution
by flat `𝒪_X`-modules. That second question is not formalized here.

A scheme is taken to be regular when every stalk is a regular local
ring, and to have finite Krull dimension when the topological Krull
dimension of its underlying space is finite. The category
`X.Modules` is the category of all sheaves of `𝒪_X`-modules, not
only the quasi-coherent ones. The parenthetical "over a field `k` if
needed" is omitted, so the statement is the more general one the
post writes first.
-/

open AlgebraicGeometry CategoryTheory Topology

namespace OMA.S_mo_112786

universe u

/-- A scheme is regular when every stalk is a regular local ring. -/
def IsRegularScheme (X : Scheme) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- `X` has finite Krull dimension. -/
def HasFiniteKrullDim (X : Scheme) : Prop :=
  topologicalKrullDim X ≠ ⊤

/-- Every sheaf of `𝒪_X`-modules on a regular noetherian scheme of
finite Krull dimension has finite injective dimension. -/
theorem main :
    ∀ (X : Scheme.{u}) [IsNoetherian X],
      IsRegularScheme X → HasFiniteKrullDim X →
        ∀ (M : X.Modules), injectiveDimension M ≠ ⊤ := by
  sorry

end OMA.S_mo_112786
