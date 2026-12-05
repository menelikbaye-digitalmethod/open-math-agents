import OMAStatements.S_mo_386182
import Mathlib
open OMA.S_mo_386182
private noncomputable def d : ℝ := (3 + Real.sqrt 5)/2
private noncomputable def A (v : ℝ) : M := !![v,1;0,-v⁻¹]
private noncomputable def B (v : ℝ) : M := !![-v⁻¹,0;d,v]
private lemma h2 : d^2 = 3*d-1 := by unfold d; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
private lemma h3 : d^3 = 8*d-3 := by rw [pow_succ,h2]; nlinarith [h2]
private lemma h4 : d^4 = 21*d-8 := by rw [pow_succ,h3]; nlinarith [h2]
private lemma bounds : 2 < d ∧ d < 3 := by unfold d; constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
private lemma rels (v : ℝ) (hv : 0 < v) : (A v - v • 1) * (A v + v⁻¹ • 1) = 0 ∧ (B v - v • 1) * (B v + v⁻¹ • 1) = 0 ∧ A v * B v * A v * B v * A v = B v * A v * B v * A v * B v := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A,B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> field_simp <;> ring_nf <;> simp only [h2,h3,h4] <;> ring
private lemma irr (v : ℝ) (hv : 0 < v) : (A v * B v - B v * A v).det ≠ 0 := by
  have hi := mul_inv_cancel₀ hv.ne'
  have h : 4 ≤ (v+v⁻¹)^2 := by nlinarith [sq_nonneg (v-v⁻¹)]
  have eq : (A v * B v - B v * A v).det = d*((v+v⁻¹)^2-d) := by
    simp [A,B,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]; field_simp; ring
  rw [eq]; exact mul_ne_zero (by linarith [bounds.1]) (by linarith [bounds.2])
private lemma cen (v : ℝ) (hv : 0 < v) : central (A v) (B v) = ((d+1)*v^2 + (3-2*d) + (d+1)*v⁻¹^2) • 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [central, words, word, A, B, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp <;> ring_nf <;> simp only [h2,h3,h4] <;> ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386182.main) := by
  intro H
  have hh := H A B (d+1) (3-2*d) (d+1) (fun v hv => ⟨(rels v hv).1,(rels v hv).2.1,(rels v hv).2.2,irr v hv,cen v hv⟩)
  linarith [bounds.1]
