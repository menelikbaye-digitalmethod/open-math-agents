import OMAStatements.S_mo_302296
import Mathlib

open OMA.S_mo_302296 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302296.main) := by
  intro h
  let f : Polynomial ℚ := X ^ 2
  let A := AdjoinRoot f
  have hr : IsReduced A := h ℚ 2 (by decide) (isUnit_iff_ne_zero.mpr (by norm_num)) A
  have hz : (AdjoinRoot.root f)^2 = 0 := by
    simpa [f] using AdjoinRoot.eval₂_root f
  have hzero := IsNilpotent.eq_zero (show IsNilpotent (AdjoinRoot.root f) from ⟨2, hz⟩)
  have hd : f ∣ X := (AdjoinRoot.mk_eq_zero.mp hzero)
  have := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_ne_zero (R := ℚ))
  simp [f] at this
