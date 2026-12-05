import Mathlib

/-!
# An uncountable principal ideal domain with countably infinitely many prime ideals

Source: MathOverflow question 338871, https://mathoverflow.net/questions/338871.
Credit: @francescog91

A localization of a domain that is itself a domain embeds the source domain.
Thus any source of a localization isomorphic to `R` can be represented in the same
universe as `R` by its image inside `R`.
-/

namespace OMA.S_mo_338871

universe u

theorem main :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsPrincipalIdealRing R)
      (_ : CharZero R),
      ¬ Countable R ∧ Countable (PrimeSpectrum R) ∧ Infinite (PrimeSpectrum R) ∧
        ¬ ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsPrincipalIdealRing A)
          (S : Submonoid A),
          ¬ Countable (PrimeSpectrum A) ∧ Nonempty (Localization S ≃+* R) := by
  sorry

end OMA.S_mo_338871

