import Mathlib

/-!
# Commutative rings as limits of their factor rings over `Spec(R)`

Source: https://mathoverflow.net/questions/233398
Credit: @artnoage

For a commutative ring `R`, consider the projective limit `L = lim_{P ∈ Spec(R)} (R / P)` over
the poset of prime ideals ordered by inclusion, together with the canonical ring map `R → L`.
The question asks whether this canonical map is an isomorphism for every reduced ring `R`.

The statement is the positive claim. Counterexamples were already indicated by David E. Speyer
in the comments of the source question; no answer was posted there.
-/

namespace OMA.S_mo_233398

/-- Elements of the projective limit `lim_{P ∈ Spec(R)} (R / P)` over the poset of prime ideals
of `R` ordered by inclusion, with transition maps `Ideal.Quotient.factor`. -/
def SpecQuotientLimit (R : Type*) [CommRing R] : Type _ :=
  { f : ∀ P : PrimeSpectrum R, R ⧸ P.asIdeal //
      ∀ (P Q : PrimeSpectrum R) (h : P.asIdeal ≤ Q.asIdeal),
        Ideal.Quotient.factor h (f P) = f Q }

/-- The canonical map `R → lim_{P ∈ Spec(R)} (R / P)` sending `r` to `(r mod P)_P`. -/
def toSpecQuotientLimit (R : Type*) [CommRing R] (r : R) : SpecQuotientLimit R :=
  ⟨fun P => Ideal.Quotient.mk P.asIdeal r, fun _ _ h => Ideal.Quotient.factor_mk h r⟩

theorem main :
    ∀ (R : Type) [CommRing R], IsReduced R → Function.Bijective (toSpecQuotientLimit R) := by
  sorry

end OMA.S_mo_233398
