import OMAStatements.S_mo_132405
import Mathlib
open Matrix
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_132405.main := by
  intro n G inst k hk d hd U hu hv he
  classical
  let j : Fin n := ⟨k.val - 1, by omega⟩
  have count (s : ℝ) : (∑ i : Fin n, if i.val < k.val then s else 0) = k.val * s := by
    have h : (Finset.univ.filter fun i : Fin n => i.val < k.val) = Finset.Iic j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      change _ ↔ i.val ≤ k.val - 1
      omega
    simp [Finset.sum_ite, h, Fin.card_Iic, j, Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
  let t := d j
  let z := fun i => max (d i - t) 0
  let Z := U * diagonal z * U.transpose
  have hz : (diagonal z).PosSemidef := Matrix.PosSemidef.diagonal (fun i => le_max_right _ _)
  have trc (W : Matrix (Fin n) (Fin n) ℝ) : (U.transpose * W * U).trace = W.trace := by rw [trace_mul_cycle, hv, one_mul]
  constructor
  · refine ⟨t, Z, ?_, ?_, ?_⟩
    · simpa [Z, conjTranspose_eq_transpose_of_trivial] using hz.mul_mul_conjTranspose_same U
    · have h : (diagonal z + t • (1 : Matrix (Fin n) (Fin n) ℝ) - diagonal d).PosSemidef := by
        have ht : t • (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun _ => t) := by ext i l; by_cases e : i = l <;> simp [e]
        rw [ht, diagonal_add, diagonal_sub]
        exact PosSemidef.diagonal (fun i => by change 0 ≤ max (d i - t) 0 + t - d i; linarith [le_max_left (d i - t) 0])
      simpa [he, Z, conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hv] using h.mul_mul_conjTranspose_same U
    · change _ = _ + (U * diagonal z * U.transpose).trace
      rw [trace_mul_cycle, hu, one_mul, trace_diagonal, ← count, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < k.val
      · have hij : i ≤ j := by change i.val ≤ k.val - 1; omega
        simp [h, z, t, max_eq_left (sub_nonneg.mpr (hd hij))]
      · have hij : j ≤ i := by change k.val - 1 ≤ i.val; omega
        simp [h, z, t, max_eq_right (sub_nonpos.mpr (hd hij))]
  · intro v hmem
    rcases hmem with ⟨s, W, hW, hS, hval⟩
    subst v
    let B := U.transpose * W * U
    have hb : B.PosSemidef := by simpa [B, conjTranspose_eq_transpose_of_trivial] using hW.mul_mul_conjTranspose_same U.transpose
    have hs : (B + s • 1 - diagonal d).PosSemidef := by
      have h := hS.mul_mul_conjTranspose_same U.transpose
      have hdiag : U.transpose * (U * diagonal d * U.transpose) * U = diagonal d := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, one_mul, Matrix.mul_assoc, hu, mul_one]
      simpa [he, B, conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hu, hdiag] using h
    rw [← trc W, ← count, Matrix.trace, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h1 := hs.diag_nonneg (i := i)
    have h2 := hb.diag_nonneg (i := i)
    simp at h1
    change (if _ then _ else _) ≤ (if _ then _ else _) + B i i
    by_cases h : i.val < k.val <;> simp [h] <;> linarith
