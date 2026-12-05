import OMAStatements.S_mo_422617
import Mathlib
open MeasureTheory OMA.S_mo_422617
private lemma trunc {q l x : ℝ} (hq : 1 < q) (hl : 0 < l) (hx : 0 ≤ x) : 0 ≤ G q l x ∧ G q l x ≤ x*D q l x ∧ 0 ≤ D q l x := by
  unfold G D
  split_ifs with h
  · have he : x^(2*q-1) = x^(2*q-2)*x := by
      rw [show 2*q-1 = (2*q-2)+1 by ring, Real.rpow_add_one' hx (by linarith)]
    rw [he]
    have hp := Real.rpow_nonneg hx (2*q-2)
    refine ⟨mul_nonneg hp hx, ?_, mul_nonneg (by linarith) hp⟩
    nlinarith [mul_nonneg (show 0 ≤ 2*q-2 by linarith) (mul_nonneg hp hx)]
  · have he : l^q = l^(q-1)*l := by rw [← Real.rpow_add_one hl.ne']; congr 1; ring
    rw [he]
    have hp := Real.rpow_pos_of_pos hl (q-1)
    refine ⟨mul_nonneg hp.le ?_, ?_, by positivity⟩
    · nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ q-1 by linarith) hp.le) (show 0 ≤ x-l by linarith), mul_nonneg hp.le hx]
    · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (l^(q-1))) (show 0 ≤ q-1 by linarith)) hl.le]

theorem OMA.solution : type_of% @OMA.S_mo_422617.main := by
  intro M E _ _ _ m n hn q l hq hl x η R v w S K hx hK A N e c t s b ie ic it is ib hid
  have ha : 0 ≤ A := by
    dsimp [A]
    have hn' : (2:ℝ) < n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  have hpt (p : M) : s p - c p - t p - (1/2:ℝ)*e p ≤ b p := by
    obtain ⟨hg,hgd,hd⟩ := trunc hq hl (hx p)
    have hy : 2*(abs (η p) *‖v p‖)*G q l (x p)*‖w p‖ ≤ (1/2:ℝ)*D q l (x p)*(abs (η p)*‖v p‖)^2 + 2*x p*G q l (x p)*‖w p‖^2 := by
      by_cases hz : D q l (x p) = 0
      · rw [hz] at hgd ⊢
        have : G q l (x p) = 0 := by linarith
        simp [this]
      · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hd (Ne.symm hz))).mp
        have hmul : 0 ≤ G q l (x p) * (x p * D q l (x p) - G q l (x p)) := mul_nonneg hg (sub_nonneg.mpr hgd)
        nlinarith [sq_nonneg (D q l (x p)*(abs (η p)*‖v p‖)-2*G q l (x p)*‖w p‖), mul_nonneg hmul (sq_nonneg ‖w p‖)]
    have hc : -(η p * inner ℝ (v p) (w p)) ≤ abs (η p)*(‖v p‖*‖w p‖) := calc
      _ ≤ |η p * inner ℝ (v p) (w p)| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) hg)
    have hy' := mul_le_mul_of_nonneg_left hy ha
    rw [mul_pow, sq_abs] at hy'
    have ht := mul_le_mul_of_nonneg_right ((neg_le_abs (R p)).trans (hK p)) (mul_nonneg (mul_nonneg (hx p) (sq_nonneg (η p))) hg)
    have hs := mul_le_mul_of_nonneg_right (le_abs_self S) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx p) (N-1)) (sq_nonneg (η p))) hg)
    dsimp [s,c,t,e,b]
    linarith only [hc',hy',ht,hs]
  have hi := integral_mono (((is.sub ic).sub it).sub (ie.const_mul (1/2:ℝ))) ib hpt
  change (∫ p, (s p - c p - t p) - (1/2:ℝ)*e p ∂m) ≤ _ at hi
  have i1 : Integrable (fun p => s p - c p) m := is.sub ic
  have i2 : Integrable (fun p => s p - c p - t p) m := i1.sub it
  have i3 : Integrable (fun p => e p + c p) m := ie.add ic
  rw [integral_sub i2 (ie.const_mul (1/2:ℝ)), integral_sub i1 it, integral_sub is ic, integral_const_mul] at hi
  rw [integral_add i3 it, integral_add ie ic] at hid
  linarith
