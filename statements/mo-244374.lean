import Mathlib

/-!
# Elliptic-curve rank in ray class fields at inert primes

Source: https://mathoverflow.net/questions/244374
Credit: @romechenko

The statement asks for infinitely many inert primes with no growth
of the Mordell-Weil rank. Since the base is imaginary quadratic and
the modulus is a single prime ideal to the first power, its ray class
field is the maximal finite abelian extension unramified elsewhere
and at most tamely ramified at that prime.
-/

namespace OMA.S_mo_244374

open scoped NumberField

def primeOver (K : Type) [Field K] (p : ℕ) : Ideal (𝓞 K) :=
  Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))

def AllowedLayer (K : Type) [Field K] (p : ℕ)
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧
    (∀ a b : L ≃ₐ[K] L, a * b = b * a) ∧
    ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ →
      let e := Q.ramificationIdx (𝓞 K)
      if Q.comap (algebraMap (𝓞 K) (𝓞 L)) = primeOver K p
        then ¬ p ∣ e
        else e = 1

def IsRayClassField (K : Type) [Field K] (p : ℕ)
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  AllowedLayer K p L ∧
    ∀ M : IntermediateField K (AlgebraicClosure K), AllowedLayer K p M → M ≤ L

noncomputable def pointRank {F : Type} [Field F] (E : WeierstrassCurve F) : Cardinal := by
  classical
  exact Module.rank ℤ E.toAffine.Point

theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → NumberField.IsTotallyComplex K →
      NumberField.classNumber K = 1 →
      ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
        let EK := E.map (algebraMap ℚ K)
        pointRank EK = pointRank E →
        {p : ℕ | p.Prime ∧ (primeOver K p).IsPrime ∧
          ∃ L : IntermediateField K (AlgebraicClosure K),
            IsRayClassField K p L ∧
              pointRank (EK.map (algebraMap K L)) = pointRank EK}.Infinite := by
  sorry

end OMA.S_mo_244374
