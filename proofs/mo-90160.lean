import OMAStatements.S_mo_90160
import Mathlib
open OMA.S_mo_90160
private lemma dotA {n : ℕ} (p : P n) (v : Fin n → ℝ) : (∑ i, rootA p i * v i) = v p.val.1 - v p.val.2 := by
 simp [rootA, sub_mul, Finset.sum_sub_distrib, ite_mul]
theorem OMA.solution : type_of% @OMA.S_mo_90160.main := by
 intro n t g l α ht
 rw [radial, add_assoc, ← Finset.sum_add_distrib]
 congr 1
 apply Finset.sum_congr rfl
 intro p _
 rw [dotA, dotA, Real.exp_sub]
 have h : Real.exp (t p.val.1) ≠ Real.exp (t p.val.2) := fun e => p.property.ne (ht (Real.exp_injective e))
 have hj := Real.exp_ne_zero (t p.val.2)
 have hd : Real.exp (t p.val.1) / Real.exp (t p.val.2) - 1 ≠ 0 := sub_ne_zero.mpr (fun e => h (by simpa using (div_eq_iff hj).mp e))
 field_simp [hd, hj, sub_ne_zero.mpr h] <;> ring
