import Mathlib

/-!
# Discrete vs. finitely generated subgroups of the adèles

Source: https://mathoverflow.net/questions/289013
Credit: @xor2k

The post first recalls that a discrete additive subgroup of `R^n` is finitely generated and asks
which additional condition forces a discrete additive subgroup `U` of `A_K^n` (`A_K` the adèle
ring of a number field `K`) to be finitely generated. It then poses the precise question:

'Refined question. Let U be as in the question. Call U_v the image of U under the projection onto
the v-factor K_v^n of A_K^n, v a place of K. Assume, in addition to discreteness of U, that there
exists a constant B>0 such that U_v is contained in the ball centered at zero and of radius B in
K_v^n, for every non-archimedean place v of K. Is U a finitely generated abelian group?'

`main` is the positive answer to the refined question.

Reading choices.
* `K` is any number field, `n` any natural number, and `A_K` is Mathlib's
  `NumberField.AdeleRing (𝓞 K) K`, the product of the infinite adèle ring (the product of the
  completions at the infinite places) and the finite adèle ring (the restricted product of the
  completions `K_v` at the maximal ideals `v` of `𝓞 K` with respect to their rings of integers),
  with its usual topology. `A_K^n` is `Fin n → A_K` with the product topology.
* `U` is an additive subgroup of `A_K^n`; discreteness is discreteness of the induced topology.
* For `u : A_K^n`, `(u i).2 v` is the component of the `i`-th coordinate of `u` at the finite
  place `v`, an element of `K_v`. The ball of radius `B` in `K_v^n` is taken for the maximum norm
  of the `v`-adic absolute value on `K_v` in Mathlib's normalisation (a uniformizer has absolute
  value `1 / N(v)`, with `N(v)` the cardinality of the residue field), and is taken closed; so the
  hypothesis is `‖(u i).2 v‖ ≤ B` for all `u ∈ U`, all finite places `v` and all `i`, with one
  constant `B > 0` for all places. (An open ball gives an equivalent hypothesis, replacing `B`
  by `B + 1`.) No condition is imposed at the archimedean places, as in the post.
* The conclusion is that the additive group `U` is finitely generated (`AddGroup.FG`).

The April 2024 data dump contains no answers to this question; later answers were not available.
-/

open NumberField IsDedekindDomain

namespace OMA.S_mo_289013

theorem main : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (U : AddSubgroup (Fin n → AdeleRing (𝓞 K) K)), DiscreteTopology U →
    (∃ B : ℝ, 0 < B ∧
      ∀ u ∈ U, ∀ (v : HeightOneSpectrum (𝓞 K)) (i : Fin n), ‖(u i).2 v‖ ≤ B) →
    AddGroup.FG U := by
  sorry

end OMA.S_mo_289013
