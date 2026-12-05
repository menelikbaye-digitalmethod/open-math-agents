import OMAStatements.S_mo_258135
import Mathlib
open OMA.S_mo_258135
private theorem prod_rot (g x y : M) (h : g.transpose * g = 1) : rot g x * rot g y = rot g (x*y) := by
  simp [rot, Matrix.mul_assoc, ← Matrix.mul_assoc g.transpose g, h]
private theorem inv_pair (g p x y : M) (h : g.transpose * g = 1) : pairing (rot g p) (rot g x) (rot g y) = pairing p x y := by
  unfold pairing
  rw [prod_rot _ _ _ h, prod_rot _ _ _ h]
  have sub (a b : M) : rot g a - rot g b = rot g (a-b) := by simp [rot, Matrix.mul_sub, Matrix.sub_mul]
  rw [sub, prod_rot _ _ _ h]
  unfold rot
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
private theorem coord (v w : V) : pairing base (mixed v) (mixed w) = v 0*w 2 + v 1*w 3 - v 2*w 0 - v 3*w 1 := by
  simp [pairing, base, mixed, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, Matrix.sub_apply]
  <;> ring
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_258135.main := by
  intro g h _ v
  simp only [form, inv_pair _ _ _ _ h, coord]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove] <;> ring
