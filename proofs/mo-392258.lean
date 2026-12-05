import OMAStatements.S_mo_392258
import Mathlib
open OMA.S_mo_392258
private lemma s2 : single 2 2 := by
  refine ⟨(by norm_num), by decide, by decide, ?_⟩
  intro q hq
  have hd : disc 2 = (2 : ℤ)^3 := by norm_num [disc]
  rw [hd]
  norm_cast
  constructor
  · intro h
    have hb := Nat.le_of_dvd (by norm_num : 0 < 8) h
    interval_cases q <;> norm_num at *
  · rintro rfl; norm_num
private lemma sm : single (-1) 2 := by
  refine ⟨(by simp), by decide, by decide, ?_⟩
  intro q hq
  have hd : disc (-1) = -((2 : ℤ)^2) := by norm_num [disc]
  rw [hd, dvd_neg]
  norm_cast
  constructor
  · intro h
    have hb := Nat.le_of_dvd (by norm_num : 0 < 4) h
    interval_cases q <;> norm_num at *
  · rintro rfl; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392258.main) := by
  intro h
  have eq : quad 2 = quad (-1) := h 2 2 s2 (-1) sm
  have hi : Complex.I ∈ quad (-1) := IntermediateField.subset_adjoin ℚ _ (by simp [Complex.I_sq])
  rw [← eq] at hi
  let R := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange
  have le : quad 2 ≤ R := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    change z^2 = (2:ℂ) at hz
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hz.trans hs.symm) with e|e
    · exact ⟨Real.sqrt 2,e.symm⟩
    · exact ⟨-Real.sqrt 2,by simpa using e.symm⟩
  obtain ⟨r,hr⟩ := le hi
  change (r : ℂ) = Complex.I at hr
  simpa using congrArg Complex.im hr
