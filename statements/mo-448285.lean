import Mathlib

open scoped RealInnerProductSpace

namespace OMA.S_mo_448285

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def alignment (u v : H) : ℝ :=
  if 0 ≤ ⟪u,v⟫ then 1 else -1

noncomputable def projection (u : H) : H →L[ℝ] H :=
  (innerSL ℝ u).smulRight u

noncomputable def scoreProduct (u x y : H) : ℝ :=
  ⟪u,x⟫ * ⟪u,y⟫

theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
    (∀ (C : H →L[ℝ] H) (l : ℝ) (u : H), ‖u‖ = 1 → C u = l • u →
      C (-u) = l • (-u) ∧ -u ≠ u ∧ ‖(-u)-u‖ = 2 ∧
      ((∀ w, C w = l • w → w ∈ Submodule.span ℝ ({u}:Set H)) →
        ∀ v, ‖v‖ = 1 → C v = l • v → v = u ∨ v = -u)) ∧
    (∀ u v : H, ‖u‖ = 1 → ‖v‖ = 1 →
      (alignment u v = 1 ∨ alignment u v = -1) ∧
      ‖u-(alignment u v) • v‖^2 = min (‖u-v‖^2) (‖u+v‖^2) ∧
      min (‖u-v‖^2) (‖u+v‖^2) = 2-2*|⟪u,v⟫| ∧
      ‖projection u-projection v‖ = Real.sqrt (1-⟪u,v⟫^2)) ∧
    (∀ u x y : H, projection (-u) = projection u ∧
      scoreProduct (-u) x y = scoreProduct u x y) ∧
    (∀ (C D : H →L[ℝ] H) (l m gap : ℝ) (u v : H),
      0 < gap → ‖u‖ = 1 → ‖v‖ = 1 → C u = l • u → D v = m • v →
      (∀ w, ⟪u,w⟫ = 0 → gap*‖w‖ ≤ ‖C w-l • w‖) →
      ‖projection u-projection v‖ ≤ (‖C-D‖+|m-l|)/gap ∧
      ‖u-(alignment u v) • v‖^2 ≤ 2*((‖C-D‖+|m-l|)/gap)^2) := by
  sorry

end OMA.S_mo_448285

