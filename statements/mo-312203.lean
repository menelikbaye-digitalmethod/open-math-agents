import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Cohen-Macaulay local ring and its quotient by minimal prime ideal

Source: https://mathoverflow.net/questions/312203
Credit: @Andyi955

Question: Assume R is a Noetherian local ring which is Cohen-Macaulay. Must there exist an ideal I
of R such that its radical is a minimal prime of R and the quotient ring R / I is still
Cohen-Macaulay?

Formalization notes:
* A commutative ring R is a Cohen-Macaulay local ring (`IsCohenMacaulayLocalRing R`) if it is a
  Noetherian local ring admitting an R-regular sequence `rs` (in the sense of
  `RingTheory.Sequence.IsRegular`, which forces `Ideal.ofList rs ≠ ⊤` and hence `rs ⊆ maximalIdeal R`)
  whose length equals `ringKrullDim R`.
* Requiring `I.radical ∈ minimalPrimes R` ensures `I ≠ ⊤`, so `R ⧸ I` is again a Noetherian local
  ring whenever R is.
-/

namespace OMA.S_mo_312203

/-- A commutative ring is a Cohen-Macaulay local ring if it is a Noetherian local ring admitting
a regular sequence whose length equals its Krull dimension. -/
def IsCohenMacaulayLocalRing (R : Type*) [CommRing R] : Prop :=
  IsLocalRing R ∧ IsNoetherianRing R ∧
    ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧
      (rs.length : WithBot ℕ∞) = ringKrullDim R

/-- MathOverflow 312203: Does every Cohen-Macaulay Noetherian local ring R admit an ideal I
whose radical is a minimal prime of R such that R ⧸ I is Cohen-Macaulay? -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      IsCohenMacaulayLocalRing R →
      ∃ I : Ideal R, I.radical ∈ minimalPrimes R ∧ IsCohenMacaulayLocalRing (R ⧸ I) := by
  sorry

end OMA.S_mo_312203
