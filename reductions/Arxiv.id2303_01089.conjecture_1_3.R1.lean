import FormalConjectures.Arxiv.«2303.01089».FurstenbergTimesPTimesQ

/-!
# Reduction of Furstenberg's times p, times q conjecture via Fourier coefficients

Furstenberg's `×p, ×q` conjecture (`Arxiv.id2303_01089.conjecture_1_3`) asserts that Lebesgue
measure is the unique atomless Borel probability measure on `𝕋 = UnitAddCircle` invariant under
both `T_p` and `T_q` for multiplicatively independent integers `p, q ≥ 2`.

Here `H1` isolates the classical Fourier uniqueness theorem on `𝕋`: any Borel probability measure
whose nonzero Fourier coefficients all vanish equals Lebesgue measure (`volume`). `H2` isolates
the open harmonic-analytic core: every atomless `T_p, T_q`-invariant Borel probability measure
has vanishing nonzero Fourier coefficients.

Credit: @IvanWest33
-/

namespace OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1

open MeasureTheory UnitAddCircle
open Nat (MultiplicativelyIndependent)

/-- Fourier uniqueness for Borel probability measures on the unit circle `𝕋`: if all nonzero
Fourier coefficients vanish, then the measure equals Lebesgue measure. -/
def H1 : Prop :=
  ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
    (∀ k : ℤ, k ≠ 0 → ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂μ = 0) →
    μ = volume

/-- Every atomless `T_p, T_q`-invariant Borel probability measure on `𝕋` (for multiplicatively
independent `p, q ≥ 2`) has all nonzero Fourier coefficients equal to zero. -/
def H2 : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → MultiplicativelyIndependent p q →
    ∀ {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
      [Arxiv.id2303_01089.MeasureTheory.IsAtomLess μ],
      MeasurePreserving (Arxiv.id2303_01089.Tn p) μ μ →
      MeasurePreserving (Arxiv.id2303_01089.Tn q) μ μ →
      ∀ k : ℤ, k ≠ 0 → ∫ x : UnitAddCircle, fourier (T := (1 : ℝ)) k x ∂μ = 0

theorem main :
    H1 → H2 → type_of% @Arxiv.id2303_01089.conjecture_1_3 := by
  intro h1 h2 p q hp hq hpq μ _ _ hmup hmuq
  exact h1 μ (h2 hp hq hpq hmup hmuq)

end OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1
