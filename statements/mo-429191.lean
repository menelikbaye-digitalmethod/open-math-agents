import Mathlib

/-!
# All sieves form a set

Source: https://mathoverflow.net/questions/429191 (schuming, 26 August 2022).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

Question: "Let 𝒰 be a universe and C a 𝒰-category (in the terms of SGA 4). In Proposition 4.2
of SGA 4, page 13, it said 'the arrows above defines a bijection of the sets of sieves of X and
the set of all subobjects of X in Ĉ' (Ĉ is the category of presheaves in 𝒰-sets on C). But why
the collection of sieves of X (or of the subobjects of X in Ĉ) is a set?"

Reading. The universe 𝒰 is the Lean universe `v`: a "𝒰-set" is a type that is `Small.{v}`.
Presheaves in 𝒰-sets on `C` are functors `Cᵒᵖ ⥤ Type v`, so the hom types of `C` are
`Type v` (`Category.{v} C`). As in the comments on the source page, the presheaf category `Ĉ`
is the one of a 𝒰-small site, so the objects of `C` form a 𝒰-small set: `Small.{v} C`.
A sieve on `X` is a Mathlib `CategoryTheory.Sieve X`. The claim stated is that the collection
of sieves on `X` is 𝒰-small, i.e. `Small.{v} (Sieve X)`. (The reason: a sieve is determined by
its set of arrows into `X`, a subset of the 𝒰-small set `Σ Y, (Y ⟶ X)`.)
-/

namespace OMA.S_mo_429191

open CategoryTheory

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [Small.{v} C] (X : C), Small.{v} (Sieve X) := by
  sorry

end OMA.S_mo_429191
