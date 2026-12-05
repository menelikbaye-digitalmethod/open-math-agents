import OMAStatements.S_mo_445170
import Mathlib

open MeasureTheory OMA.S_mo_445170
open scoped BigOperators

private theorem sign_norm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]

private theorem density_bound (F : Curv) (r : ℝ) (hr : ∀ a b i j, ‖F a b i j‖ ≤ r) :
    ‖c3Density F‖ ≤
      (1 + ‖(Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8‖ * (64 * (6 * 720))) * r ^ 3 := by
  classical
  have h0 : 0 ≤ r := (norm_nonneg (F 0 0 0 0)).trans (hr 0 0 0 0)
  unfold c3Density
  rw [norm_mul]
  have hs : ‖(∑ j : Fin 3 → Fin 4, if StrictMono j then
      ∑ p : Equiv.Perm (Fin 3), ∑ s : Equiv.Perm (Fin 6),
        (((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign s : ℤ) : ℂ)) *
          (F (s 0) (s 1) (j 0) (j (p 0)) *
           F (s 2) (s 3) (j 1) (j (p 1)) *
           F (s 4) (s 5) (j 2) (j (p 2))) else 0)‖ ≤ 64 * (6 * (720 * r ^ 3)) := by
    calc
      _ ≤ ∑ _j : Fin 3 → Fin 4, 6 * (720 * r ^ 3) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        split_ifs
        · calc
            _ ≤ ∑ _p : Equiv.Perm (Fin 3), 720 * r ^ 3 := by
              apply (norm_sum_le _ _).trans
              apply Finset.sum_le_sum
              intro p hp
              calc
                _ ≤ ∑ _s : Equiv.Perm (Fin 6), r ^ 3 := by
                  apply (norm_sum_le _ _).trans
                  apply Finset.sum_le_sum
                  intro s hs
                  simp only [norm_mul, sign_norm, one_mul]
                  simpa [pow_succ] using
                    mul_le_mul (mul_le_mul (hr _ _ _ _) (hr _ _ _ _) (norm_nonneg _) h0)
                      (hr _ _ _ _) (norm_nonneg _) (mul_nonneg h0 h0)
                _ = _ := by simp [Fintype.card_perm] <;> norm_num
            _ = _ := by simp [Fintype.card_perm] <;> norm_num
        · simpa using (show 0 ≤ 6 * (720 * r ^ 3) by positivity)
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
  nlinarith [pow_nonneg h0 3]

theorem OMA.solution : type_of% @OMA.S_mo_445170.main := by
  refine ⟨1 + ‖(Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8‖ * (64 * (6 * 720)), by positivity, ?_⟩
  intro M _ μ F r c hr hri hci hc
  let C : ℝ := 1 + ‖(Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8‖ * (64 * (6 * 720))
  change |(c : ℝ)| ≤ C * ∫ x, r x ^ 3 ∂μ
  calc
    |(c : ℝ)| = ‖(c : ℂ)‖ := by rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∫ x, c3Density (F x) ∂μ‖ := by rw [hc]
    _ ≤ ∫ x, ‖c3Density (F x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * r x ^ 3 ∂μ := integral_mono_ae hci.norm (hri.const_mul C)
      (Filter.Eventually.of_forall fun x => density_bound (F x) (r x) (hr x))
    _ = _ := integral_const_mul _ _
