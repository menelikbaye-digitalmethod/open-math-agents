import Mathlib

/-!
# It is possible, without adding further hypotheses, to refine Rouche's theorem in order to obtain a finer localization of the zeros?

Source: https://mathoverflow.net/questions/413049
Credit: @marcusbuffett

Use the minimum boundary modulus gap to cut out a closed sublevel set
in the closure of the region. The threshold is half the boundary gap.
-/

namespace OMA.S_mo_413049

open Set

/-- The difference of the two moduli in Rouché's boundary condition. -/
noncomputable def modulusGap (f g : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖f z‖ - ‖g z‖

/-- A region specified by a boundary threshold and the moduli of the two functions. -/
noncomputable def localization (D : Set ℂ) (f g : ℂ → ℂ) : Set ℂ :=
  {z ∈ closure D | modulusGap f g z ≤ sInf (modulusGap f g '' frontier D) / 2}

theorem main :
    ∀ (G D : Set ℂ) (f g : ℂ → ℂ),
    IsOpen G → IsOpen D → IsCompact (closure D) → closure D ⊆ G →
    AnalyticOnNhd ℂ f G → AnalyticOnNhd ℂ g G →
    (∀ z ∈ frontier D, ‖g z‖ < ‖f z‖) →
    IsCompact (localization D f g) ∧ localization D f g ⊆ D ∧
      ∀ z ∈ D, f z + g z = 0 → z ∈ localization D f g := by
  sorry

end OMA.S_mo_413049
