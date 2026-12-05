import Mathlib

/-!
# Annihilator of a closed subgroup of adeles

Source: https://mathoverflow.net/questions/269823
Credit: @harryxo

For a number field, let the local subgroup be the whole completion at each
infinite place and a fractional-ideal power at each finite place, integral at
all but finitely many places. Is the annihilator of this product the product
of the local annihilators? The resulting local groups are zero at infinite
places and have exponent equal to the conductor exponent minus the given
subgroup exponent at finite places.

Formalization notes:
* The two factors of `NumberField.AdeleRing` provide the infinite-place and
  finite-place coordinates. The product identities are stated as pointwise
  membership equivalences for adeles.
* The fractional ideal of exponent `n` is the ball with multiplicative
  valuation at most `WithZero.exp (-n)`. This includes negative exponents.
* The local components of the standard character are parameters. The relevant
  data are nontriviality at infinite places and the largest fractional ideal
  on which each finite-place character is trivial. The conductor exponents
  vanish at all but finitely many places, so the finite-place product has
  only finitely many nonidentity factors on every adele.
-/

namespace OMA.S_mo_269823

open NumberField IsDedekindDomain Filter

variable {K : Type*} [Field K] [NumberField K]

abbrev FinitePlace (K : Type*) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

def inBall (v : FinitePlace K) (n : ℤ) (x : v.adicCompletion K) : Prop :=
  Valued.v x ≤ WithZero.exp (-n)

structure LocalCharacters (K : Type*) [Field K] [NumberField K] where
  infinite : (v : InfinitePlace K) → AddChar v.Completion Circle
  finite : (v : FinitePlace K) → AddChar (v.adicCompletion K) Circle
  conductor : FinitePlace K → ℤ
  infinite_nontrivial : ∀ v, ∃ x, infinite v x ≠ 1
  conductor_spec : ∀ v d, (∀ x, inBall v d x → finite v x = 1) ↔ conductor v ≤ d
  conductor_eventually_zero : ∀ᶠ v in cofinite, conductor v = 0

noncomputable def adelicCharacter (ψ : LocalCharacters K) (a : AdeleRing (𝓞 K) K) : Circle :=
  (∏ v, ψ.infinite v (a.1 v)) * ∏ᶠ v, ψ.finite v (a.2 v)

theorem main : ∀ (K : Type*) [Field K] [NumberField K]
    (ψ : LocalCharacters K) (n : FinitePlace K → ℤ),
    (∀ᶠ v in cofinite, n v = 0) → ∀ a : AdeleRing (𝓞 K) K,
    let annihilates := ∀ b : AdeleRing (𝓞 K) K,
      (∀ v, inBall v (n v) (b.2 v)) → adelicCharacter ψ (a * b) = 1
    (annihilates ↔
      (∀ v x, ψ.infinite v (a.1 v * x) = 1) ∧
      (∀ v x, inBall v (n v) x → ψ.finite v (a.2 v * x) = 1)) ∧
    (annihilates ↔
      (∀ v, a.1 v = 0) ∧
      (∀ v, inBall v (ψ.conductor v - n v) (a.2 v))) := by
  sorry

end OMA.S_mo_269823
