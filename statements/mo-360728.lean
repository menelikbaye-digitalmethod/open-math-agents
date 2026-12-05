import Mathlib

/-!
# MathOverflow 360728

Source: https://mathoverflow.net/questions/360728

Let `(R, m)` be a local Cohen-Macaulay domain which is analytically
unramified (the `m`-adic completion of `R` is reduced), and let
`R̄` be the integral closure of `R` in its fraction field (which is
then module-finite over `R`). The conductor is
`C_R = { r ∈ R : r R̄ ⊆ R }`. The question is whether `C_R` can ever
be contained in a parameter ideal (an ideal `I` with radical `m` and
`μ(I) = dim R`).
-/

open IsLocalRing Ideal

/-- Depth of a module, as the supremum of the lengths of regular
sequences. -/
noncomputable def Module.depth (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : ℕ∞ :=
  sSup { (rs.length : ℕ∞) | (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs) }

/-- A local ring is Cohen-Macaulay if its depth equals its Krull
dimension. -/
def IsCohenMacaulayLocal (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  (Module.depth R R : WithBot ℕ∞) = ringKrullDim R

/-- A parameter ideal of a local ring is an ideal with radical equal to
the maximal ideal and with as many generators as the dimension. -/
def IsParameterIdeal {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I.radical = maximalIdeal R ∧ (I.spanFinrank : WithBot ℕ∞) = ringKrullDim R

/-- The conductor of `R` in its integral closure: elements of `R` that
multiply the integral closure back into `R`. -/
def integralClosureConductor (R : Type*) [CommRing R] [IsDomain R] : Set R :=
  { r : R | ∀ (x : integralClosure R (FractionRing R)),
      ∃ y : R, algebraMap R (integralClosure R (FractionRing R)) y = r • x }

namespace OMA.S_mo_360728

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R)
      (_ : IsNoetherianRing R),
      IsCohenMacaulayLocal R ∧
        IsReduced (AdicCompletion (maximalIdeal R) R) ∧
          Module.Finite R (integralClosure R (FractionRing R)) ∧
            ∃ (I : Ideal R), IsParameterIdeal I ∧
              integralClosureConductor R ⊆ (I : Set R) := by
  sorry

end OMA.S_mo_360728
