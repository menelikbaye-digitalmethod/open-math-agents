import Mathlib
/-!
# Is surjectivity for morphisms of schemes local on the domain?
Source: https://mathoverflow.net/questions/201234
Credit: @Aryan-Poonacha
The source tests locality by restricting a morphism along each member of a covering of its domain. It names the Zariski, flat (fppf), and étale topologies.
-/
namespace OMA.S_mo_201234

open AlgebraicGeometry CategoryTheory

theorem main : ∀ K : Precoverage Scheme.{0},
    K = Scheme.zariskiPrecoverage ∨ K = Scheme.fppfPrecoverage ∨ K = Scheme.etalePrecoverage →
    (show MorphismProperty Scheme from @Surjective).IsLocalAtSource K := by
  sorry

end OMA.S_mo_201234
