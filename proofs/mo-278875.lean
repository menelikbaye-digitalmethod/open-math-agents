import OMAStatements.S_mo_278875
import Mathlib

namespace OMA.S_mo_278875
private abbrev K := GaloisField 2 2
private abbrev S := Matrix.SpecialLinearGroup (Fin 2) K
private abbrev M := Matrix (Fin 2) (Fin 2) K

private theorem tr_sq (A : M) : (A^2).trace = A.trace^2 := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, pow_two A]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h := CharP.cast_eq_zero K 2
  push_cast at h
  linear_combination (A 0 1 * A 1 0 - A 0 0 * A 1 1) * h

private theorem sq_of_trace (A : M) (ht0 : A 0 0 + A 1 1 = 0)
    (hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) : A * A = 1 := by
  have hc2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  ext i j
  fin_cases i <;> fin_cases j
  · change (A*A) 0 0 = 1
    rw [(Matrix.two_mul_expl A A).1]
    linear_combination A 0 0 * ht0 - hd - hc2
  · change (A*A) 0 1 = 0
    rw [(Matrix.two_mul_expl A A).2.1]
    linear_combination A 0 1 * ht0
  · change (A*A) 1 0 = 0
    rw [(Matrix.two_mul_expl A A).2.2.1]
    linear_combination A 1 0 * ht0
  · change (A*A) 1 1 = 1
    rw [(Matrix.two_mul_expl A A).2.2.2]
    linear_combination A 1 1 * ht0 - hd - hc2

private theorem no_four (x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) : orderOf x ≠ 4 := by
  let π := QuotientGroup.mk' (Subgroup.center S)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center S) x
  intro ho
  have hp := pow_orderOf_eq_one (π y)
  change orderOf (π y) = 4 at ho
  rw [ho, ← map_pow] at hp
  have hc := (QuotientGroup.eq_one_iff (N := Subgroup.center S) (y ^ 4)).mp hp
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  norm_num at hr
  have hr' : r = 1 := by simpa [sq_eq_one_iff, CharTwo.neg_eq] using hr
  subst r
  have h4 : (y : M)^4 = 1 := by simpa [Matrix.SpecialLinearGroup.coe_pow] using he.symm
  have ht := congrArg Matrix.trace h4
  rw [show (y : M)^4 = ((y : M)^2)^2 by rw [← pow_mul], tr_sq, tr_sq] at ht
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ht0 : (y : M).trace = 0 := by simpa [Matrix.trace_one, htwo] using ht
  rw [Matrix.trace_fin_two] at ht0
  have hd := Matrix.SpecialLinearGroup.det_coe y
  rw [Matrix.det_fin_two] at hd
  have h2 : y ^ 2 = 1 := by
    apply Subtype.ext
    change ((y^2 : S) : M) = 1
    rw [Matrix.SpecialLinearGroup.coe_pow, pow_two]
    exact sq_of_trace _ ht0 hd
  have hh : (π y)^2 = 1 := by rw [← map_pow, h2, map_one]
  have := orderOf_dvd_of_pow_eq_one hh
  rw [ho] at this
  norm_num at this
end OMA.S_mo_278875

open OMA.S_mo_278875 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278875.main) := by
  intro h
  obtain ⟨f, _, hf, _⟩ := h 2 2 2 (by decide) (by decide) (by decide)
  let a : Axes 2 := ⟨Finset.univ, by simp⟩
  exact no_four (f a) (hf a)
