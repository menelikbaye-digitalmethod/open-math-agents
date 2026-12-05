import Mathlib

/-!
# The fraction-field quotient and the injective hull of a residue field

MathOverflow 260038, *Explicit description of injective hull of a residue field?*
https://mathoverflow.net/questions/260038

The question asks whether the fraction field of the completed local ring modulo that
completed ring is the injective hull of the residue field as a module over the original
Noetherian domain. We state the formula whenever the completion is a domain, so that
its fraction field exists.
-/

namespace OMA.S_mo_260038

abbrev CompletedAtPrime {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime] :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)

abbrev FractionQuotient {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime] :=
  FractionRing (CompletedAtPrime p) ⧸
    ((Algebra.linearMap (CompletedAtPrime p) (FractionRing (CompletedAtPrime p))).range
      |>.restrictScalars A)

theorem main : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] [IsDomain (CompletedAtPrime p)],
    Module.Injective A (FractionQuotient p) ∧
      ∃ i : p.ResidueField →ₗ[A] FractionQuotient p,
        Function.Injective i ∧
          ∀ N : Submodule A (FractionQuotient p), N ≠ ⊥ → N ⊓ LinearMap.range i ≠ ⊥ := by
  sorry

end OMA.S_mo_260038
