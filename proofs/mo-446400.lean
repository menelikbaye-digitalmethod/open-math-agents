import OMAStatements.S_mo_446400
import Mathlib
open OMA.S_mo_446400
private lemma qneg {K : Type*} [Field K] [CharZero K] (x : K) : Q (-x) = Q x := by
  unfold Q
  congr 1
  ext n
  simp [neg_div, pow_mul]
private lemma qc {K : Type*} [Field K] [CharZero K] (x : K) : PowerSeries.constantCoeff (Q x) = 1 := by
  simp [Q, PowerSeries.constantCoeff_mk]
theorem OMA.solution : type_of% @OMA.S_mo_446400.main := by
  intro K _ _ r x a
  have h : PowerSeries.constantCoeff (∏ i, Q (x i)) = 1 := by simp [qc]
  simp only [qneg, Finset.prod_mul_distrib]
  rw [← sq]
  constructor
  · rintro ⟨ha, hs⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
    · exact e
    · rw [e, map_neg, h] at ha
      exfalso
      exact (by norm_num : (-1 : K) ≠ 1) ha
  · rintro rfl
    exact ⟨h, rfl⟩
