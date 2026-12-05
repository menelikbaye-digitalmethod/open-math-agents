import Mathlib

/-!
Homological characterization of perfect resolutions over left Artinian rings.

Source: https://mathoverflow.net/questions/435714

The question assumes that, for a finitely generated left module `M`, the groups
`Ext^i_R(M,N)` vanish in sufficiently high degrees for every finitely generated
left module `N`, with a bound allowed to depend on `N`. It asks whether `M` has
a finite resolution by finitely generated projective modules, and specifically
asks whether the answer is positive when `R` is left Artinian. Jeremy Rickard
answers the left Artinian question in the source discussion.
https://mathoverflow.net/questions/435714#comment-1122566

Formalization notes
* `main` is the question under the left Artinian hypothesis. `IsArtinianRing R`
  is the descending chain condition on left ideals, and `ModuleCat R` is the
  category of left `R`-modules. The ring and the modules share an arbitrary
  universe, as required by the universe of the Ext construction.
* A subsingleton Ext group is the zero group. Each coefficient module `N`
  has its own eventual vanishing bound.
* The conclusion is a finite projective dimension. This is equivalent to a finite
  resolution by finitely generated projectives for a finitely generated module
  over a left Artinian ring. The ring is left Noetherian, so successively taking
  kernels of surjections from finite free modules keeps the syzygies finitely
  generated. Finite projective dimension makes the last syzygy projective.
-/

open CategoryTheory CategoryTheory.Abelian

namespace OMA.S_mo_435714

universe u

theorem main : ∀ (R : Type u) [Ring R] [IsArtinianRing R] (M : ModuleCat.{u} R),
    Module.Finite R M →
    (∀ N : ModuleCat.{u} R, Module.Finite R N →
      ∃ k : ℕ, ∀ i : ℕ, k ≤ i → Subsingleton (Ext M N i)) →
    ∃ n : ℕ, HasProjectiveDimensionLE M n := by
  sorry

end OMA.S_mo_435714
