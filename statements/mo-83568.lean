import Mathlib

/-!
# Height of maximal homogeneous ideals

Source: https://mathoverflow.net/questions/83568
Credit: @faddat

The question, quoted: Let `R = ⊕_{n ≥ 0} R_n` be a graded Noetherian commutative ring and suppose `R_0`
is Artinian. Do all maximal homogeneous ideals of `R` have the same height?

Formalisation choices.
* A graded commutative ring is a commutative ring `R` with a family `𝒜 : ℕ → AddSubgroup R` of
  additive subgroups forming an internal grading, i.e. Mathlib's `GradedRing 𝒜`
  (`1 ∈ 𝒜 0`, `𝒜 i * 𝒜 j ⊆ 𝒜 (i + j)`, and `R` is the internal direct sum of the `𝒜 n`).
* `R_0` is the degree-zero part `𝒜 0` with the ring structure it inherits from `R`
  (Mathlib's `SetLike.GradeZero` instances); it is assumed to be an Artinian ring.
* A maximal homogeneous ideal is an ideal that is maximal among the proper homogeneous
  ideals of `R`: this is `IsMaximalHomogeneous` below. (The asker notes that under the
  hypotheses these are exactly the ideals `𝔭 ⊕ R_{>0}` with `𝔭` a prime of `R_0`.)
* The height of an ideal is Mathlib's `Ideal.height` (valued in `ℕ∞`).

The statement is the asked claim: any two maximal homogeneous ideals have the same height.
-/

namespace OMA.S_mo_83568

/-- `I` is maximal among the proper homogeneous ideals of the graded ring `(R, 𝒜)`. -/
def IsMaximalHomogeneous {R : Type} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
    (I : Ideal R) : Prop :=
  I.IsHomogeneous 𝒜 ∧ I ≠ ⊤ ∧
    ∀ J : Ideal R, J.IsHomogeneous 𝒜 → I ≤ J → J ≠ ⊤ → J = I

/-- In an `ℕ`-graded Noetherian commutative ring with Artinian degree-zero part, all maximal
homogeneous ideals have the same height. -/
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜], IsArtinianRing (𝒜 0) →
    ∀ I J : Ideal R, IsMaximalHomogeneous 𝒜 I → IsMaximalHomogeneous 𝒜 J →
      I.height = J.height := by
  sorry

end OMA.S_mo_83568
