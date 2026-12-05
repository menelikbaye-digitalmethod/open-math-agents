import OMAStatements.S_mo_350765
import Mathlib

-- Credit: @ivillar, @etaubman

open scoped Matrix.Norms.Elementwise
open Matrix

private noncomputable def M (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + c, -c * s; -c * s, c * s ^ 2]

private noncomputable def R (d s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1 / s; 1 / s, d / s ^ 2]

private def emb : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩

private lemma M_inv (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0) : (M c s)⁻¹ = R (1 + c⁻¹) s := by
  refine Matrix.inv_eq_right_inv (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    (simp [M, R, Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring)

private lemma M_pd (c s : ℝ) (hc : 0 < c) (hs : s ≠ 0) : (M c s).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [M], fun x hx => ?_⟩
  have hval : star x ⬝ᵥ (M c s *ᵥ x) = x 0 ^ 2 + c * (x 0 - s * x 1) ^ 2 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hval]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 => hx (funext fun i => by fin_cases i <;> assumption)
    rw [h0, zero_sub, zero_pow two_ne_zero, zero_add, neg_sq]
    positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (by positivity)

private lemma M_sub (c s : ℝ) (hc : 1 + c ≠ 0) : ((M c s).submatrix emb emb)⁻¹ = !![(1 + c)⁻¹] := by
  rw [show (M c s).submatrix emb emb = !![1 + c] from Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl]
  refine Matrix.inv_eq_right_inv (Matrix.ext fun i j => ?_)
  fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350765.main) := by
  rintro ⟨C, hC, h⟩
  let s : ℝ := 6 * C + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have key := h 2 1 emb (M 1 s) (M (1 / 2) s) (M_pd 1 s one_pos hs.ne')
    (M_pd (1 / 2) s (by norm_num) hs.ne')
  rw [M_inv 1 s one_ne_zero hs.ne', M_inv (1 / 2) s (by norm_num) hs.ne',
    M_sub 1 s (by norm_num), M_sub (1 / 2) s (by norm_num)] at key
  have hup : ‖R (1 + 1⁻¹) s - R (1 + (1 / 2)⁻¹) s‖ ≤ 1 / s ^ 2 := by
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j; fin_cases i <;> fin_cases j
    · simp [R]; positivity
    · simp [R]; positivity
    · simp [R]; positivity
    · have e11 : (R (1 + 1⁻¹) s - R (1 + (1 / 2)⁻¹) s) 1 1 = -(1 / s ^ 2) := by simp [R]; ring
      change ‖(R (1 + 1⁻¹) s - R (1 + (1 / 2)⁻¹) s) 1 1‖ ≤ _
      rw [e11, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlo : (1 / 6 : ℝ) ≤ ‖(!![(1 + (1 : ℝ))⁻¹] - !![(1 + (1 / 2 : ℝ))⁻¹] : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
    have h0 := Matrix.norm_entry_le_entrywise_sup_norm
      (!![(1 + (1 : ℝ))⁻¹] - !![(1 + (1 / 2 : ℝ))⁻¹] : Matrix (Fin 1) (Fin 1) ℝ) (i := 0) (j := 0)
    rw [Real.norm_eq_abs] at h0
    change |(1 + (1 : ℝ))⁻¹ - (1 + (1 / 2 : ℝ))⁻¹| ≤ _ at h0
    linarith [neg_le_abs ((1 + (1 : ℝ))⁻¹ - (1 + (1 / 2 : ℝ))⁻¹)]
  have h5 : (1 / 6 : ℝ) ≤ C * (1 / s ^ 2) := hlo.trans (key.trans (mul_le_mul_of_nonneg_left hup hC.le))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h5
  nlinarith [show 1 ≤ s by dsimp [s]; linarith]
