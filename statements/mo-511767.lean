import Mathlib

/-!
# Costs of confining Brownian motion to an interval

Source: https://mathoverflow.net/questions/511767
Credit: @romechenko

The pathwise Lipschitz envelope gives a lower bound for the adapted
peak-force problem. The quadratic-energy variant has a separate exact
value, given by the logarithm of Brownian survival probability.
The latter minimizes expected squared force; the original finite-p
question places the root inside the expectation.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_511767

abbrev Path := C(ℝ≥0, ℝ)

noncomputable local instance : MeasurableSpace Path := borel Path

noncomputable def past (t : ℝ≥0) : MeasurableSpace Path :=
  ⨆ s : Set.Iic t, MeasurableSpace.comap (fun w : Path => w s.val) (borel ℝ)

def CappedControl (T : ℝ≥0) (w K : Path) (L : ℝ) : Prop :=
  0 ≤ L ∧ K 0 = 0 ∧ (∀ t ≤ T, |w t + K t| ≤ 1) ∧
    ∀ s t, s < t → t ≤ T → |K t - K s| ≤ L * ((t : ℝ) - s)

noncomputable def envelopeCost (T : ℝ≥0) (w : Path) : ℝ :=
  max
    (sSup (insert 0 {a : ℝ | ∃ t : ℝ≥0, 0 < t ∧ t ≤ T ∧
      a = (|w t| - 1) / (t : ℝ)}))
    (sSup (insert 0 {a : ℝ | ∃ s t : ℝ≥0, s < t ∧ t ≤ T ∧
      a = (|w t - w s| - 2) / ((t : ℝ) - s)}))

noncomputable def pathEnergy (T : ℝ≥0) (u : ℝ → Path → ℝ) (w : Path) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), (u t w) ^ 2

def IsEnergyControl (T : ℝ≥0) (P : Measure Path) (u : ℝ → Path → ℝ) : Prop :=
  Measurable (fun z : ℝ × Path => u z.1 z.2) ∧
    (∀ t : ℝ≥0, @Measurable Path ℝ (past t) _ (u t)) ∧
    (∀ᵐ w ∂P, IntervalIntegrable (fun t => (u t w) ^ 2) volume 0 T ∧
      ∀ t : ℝ≥0, t ≤ T →
        |w t + (∫ s in (0 : ℝ)..(t : ℝ), u s w)| ≤ 1) ∧
    Integrable (pathEnergy T u) P

theorem main :
    (∀ (T : ℝ≥0) (w : Path), 0 < T → w 0 = 0 →
      IsLeast {L : ℝ | ∃ K : Path, CappedControl T w K L} (envelopeCost T w)) ∧
    (∀ (T : ℝ≥0) (P : Measure Path) [IsProbabilityMeasure P], 0 < T →
      IsBrownianReal (fun t w => w t) P →
      let survival := P.real {w : Path | ∀ t : ℝ≥0, t ≤ T → |w t| ≤ 1}
      0 < survival ∧ IsLeast
        {a : ℝ | ∃ u : ℝ → Path → ℝ, IsEnergyControl T P u ∧
          a = ∫ w, pathEnergy T u w ∂P}
        (-Real.log survival)) := by
  sorry

end OMA.S_mo_511767
