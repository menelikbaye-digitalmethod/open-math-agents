import Mathlib

open MeasureTheory MeasureTheory.Measure Set

namespace OMA.S_mo_470836

abbrev Time := Set.Icc (0 : ℝ) 2

def start : Time := ⟨0, by norm_num⟩
def middle : Time := ⟨1, by norm_num⟩

abbrev Path := {x : C(Time, ℝ) // x start = 0}

instance : MeasurableSpace Path := borel Path
instance : BorelSpace Path := ⟨rfl⟩

def evalAt (u : Time) (w : Path) : ℝ := w.val u

abbrev pathHistory (t : ℝ) : MeasurableSpace Path :=
  ⨆ u : Time, ⨆ _ : (u : ℝ) ≤ t, MeasurableSpace.comap (evalAt u) inferInstance

noncomputable def terminal (w : Path) : ℝ :=
  if 0 < evalAt middle w then 1 else 0

noncomputable def drift (t : ℝ) (w : Path) : ℝ :=
  if 1 < t then terminal w else 0

theorem main :
    (∀ t : ℝ, StronglyMeasurable[pathHistory t] (drift t)) ∧
    (∀ w : Path, (∫ t in (0 : ℝ)..2, drift t w) = terminal w) ∧
    (∀ (μ : Measure Path) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ],
      μ[terminal | pathHistory 2] = terminal ∧
      ∀ φ : Path → ℝ, Continuous φ → ¬ φ =ᵐ[μ] μ[terminal | pathHistory 2]) := by
  sorry

end OMA.S_mo_470836
