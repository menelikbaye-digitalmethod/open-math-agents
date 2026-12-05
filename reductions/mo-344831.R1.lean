import OMAStatements.S_mo_344831

namespace OMA.R_mo_344831_R1
open OMA.S_mo_344831
open MeasureTheory
def H1 : Prop := ∀ L:ℝ, 0<L → ∀ u:ℝ→ℝ, ContDiff ℝ 1 u →
  bulk L u = alpha L*ends L u + defect L u
def H2 : Prop := ∀ L:ℝ, ContDiff ℝ 1 (extremal L) ∧ defect L (extremal L)=0 ∧ 0<ends L (extremal L)
def H3 : Prop := ∀ L:ℝ, 0<L → 0<alpha L ∧ ∀ u:ℝ→ℝ, 0≤defect L u

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_344831.main := by
  intro square mode sign L hL
  obtain ⟨ha,hd⟩ := sign L hL
  constructor
  · intro u hu
    have e := square L hL u hu
    have he : ends L u ≤ (alpha L)⁻¹*bulk L u := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ ha).mpr
      nlinarith [hd u]
    linarith
  · intro K hK
    obtain ⟨hs,hzero,hpos⟩ := mode L
    have e := square L hL _ hs
    rw [hzero, add_zero] at e
    have b : 0<bulk L (extremal L) := e.symm ▸ mul_pos ha hpos
    have he : ends L (extremal L) = (alpha L)⁻¹*bulk L (extremal L) := by
      rw [e, ← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    have h := hK (extremal L) hs
    rw [he] at h
    apply (le_of_mul_le_mul_right _ b)
    linarith

end OMA.R_mo_344831_R1
