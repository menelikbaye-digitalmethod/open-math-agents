import OMAStatements.S_mo_392169
import Mathlib
open OMA.S_mo_392169
private theorem commShift {A : Type*} [Ring A] [Algebra ℚ A] (q a b : ℚ) (hq : q ≠ 1) (hab : a-1=(q-1)*b) (k X : A) :
 k*X=a • (X*k) ↔ ((q-1)⁻¹ • (k-1))*X-X*((q-1)⁻¹ • (k-1))=b • (X*k) := by
  have hn : q-1 ≠ 0 := sub_ne_zero.mpr hq
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, inv_smul_eq_iff₀ hn, smul_smul, ← hab, sub_smul, one_smul, sub_mul, mul_sub, one_mul, mul_one]
  constructor <;> intro h <;> linear_combination (norm := abel) h

theorem OMA.solution : type_of% @OMA.S_mo_392169.main := by
  intro A _ _
  constructor
  · intro q h0 h1 hm k J E F
    have hn : q-1 ≠ 0 := sub_ne_zero.mpr h1
    have hp : q+1 ≠ 0 := by intro h; apply hm; linarith
    have hd : q-q⁻¹ ≠ 0 := by intro h; field_simp at h; apply hn; rcases mul_eq_zero.mp (show (q-1)*(q+1)=0 by nlinarith) with h|h <;> tauto
    unfold DJ Family K
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    simp only [add_sub_cancel]
    rw [← commShift q (q^2) (q+1) h1 (by ring), ← commShift q (1/q^2) (-(q+1)/q^2) h1 (by field_simp; ring)]
    have hc : q/(q+1)*(q-1)⁻¹=(q-q⁻¹)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, eq_div_iff hd]
      field_simp <;> ring
    constructor <;> rintro ⟨u,v,x,y,z⟩ <;> refine ⟨u,v,x,y,?_⟩
    all_goals
      have he : (k-1)*(1+J)=k-J := by rw [sub_mul,mul_add,u,mul_one,one_mul]; abel
    · rw [smul_mul_assoc, smul_smul, hc, he, eq_inv_smul_iff₀ hd]; exact z
    · rw [smul_mul_assoc, smul_smul, hc, he, eq_inv_smul_iff₀ hd] at z; exact z
  · intro T J E F
    norm_num [Family,K]
    rintro rfl
    rw [mul_add, mul_one, ← two_smul ℚ T, smul_smul]
    norm_num [two_mul,two_smul]
