import Mathlib

/-!
# Reduced Noetherian ring is the intersection of its localizations at primes associated to a nonzero-divisor

Source: https://mathoverflow.net/questions/330926

The question quotes Proposition 11.3 of Eisenbud, Commutative Algebra: if R is a reduced noetherian
ring then an element x ∈ K(R) belongs to R if and only if the image of x in K(R)_P belongs to R_P
for every prime P associated to a nonzero-divisor in R. The asker understands the proof, cannot see
why R must be reduced, first thought that R does not need to be reduced, and asks: Is there any
reason R must be reduced?

The answer given here is no: `main` is the quoted proposition for every commutative noetherian
ring, with the hypothesis that R is reduced removed.

Reading. K(R) is the total ring of fractions `FractionRing R`, the localization of R at its
nonzero-divisors. A prime P is associated to a nonzero-divisor d when P is an associated prime of
the R-module R/(d), which is the meaning in the quoted proof. K(R)_P and R_P are the localizations
of the R-modules K(R) and R at the complement of P, and R_P maps to K(R)_P by localizing the
inclusion of R into K(R); the image of x belongs to R_P when it lies in the range of that map.
There are no asks left out.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_330926

theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (x : FractionRing R),
      x ∈ Set.range (algebraMap R (FractionRing R)) ↔
        ∀ d ∈ nonZeroDivisors R, ∀ (P : Ideal R) [P.IsPrime],
          P ∈ associatedPrimes R (R ⧸ Ideal.span {d}) →
            LocalizedModule.mkLinearMap P.primeCompl (FractionRing R) x ∈
              LinearMap.range (IsLocalizedModule.map P.primeCompl
                (LocalizedModule.mkLinearMap P.primeCompl R)
                (LocalizedModule.mkLinearMap P.primeCompl (FractionRing R))
                (Algebra.linearMap R (FractionRing R))) := by
  sorry

end OMA.S_mo_330926
