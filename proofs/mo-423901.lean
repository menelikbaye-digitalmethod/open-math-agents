import OMAStatements.S_mo_423901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423901.main := by
  intro G _ Pm Pp w hproper hgen hi hconj
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, p, hp, rfl⟩
  have hw : w ∈ Pp := by
    have hy : w * p * w ∈ Pp := (hconj _).mpr ⟨p, hp, rfl⟩
    simpa [mul_assoc] using Pp.mul_mem (Pp.inv_mem hx) hy
  have hle : Pm ≤ Pp := by
    intro q hq
    have h : w * q * w ∈ Pp := (hconj _).mpr ⟨q, hq, rfl⟩
    have hh := Pp.mul_mem (Pp.inv_mem hw) (Pp.mul_mem h (Pp.inv_mem hw))
    simpa [← mul_assoc] using hh
  exact hproper ((sup_eq_right.mpr hle).symm.trans hgen)
