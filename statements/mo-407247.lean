import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_mo_407247

noncomputable def u : ℝ → ℝ := fun x => x * (1 - x)

theorem main :
    ¬ ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v n) ∧ HasCompactSupport (v n) ∧
        tsupport (v n) ⊆ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_407247
