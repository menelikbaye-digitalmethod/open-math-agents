import OMAStatements.S_mo_244952
import Mathlib
open OMA.S_mo_244952
private lemma bounds {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {u : ℤ → ℂ} (hu : H2 u) : Summable (energy t u) ∧ Summable (fun n => ‖u n‖^2) := by
  have w (n : ℤ) : 0 ≤ wt n := sq_nonneg _
  constructor
  · apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hu
    intro n
    unfold energy
    apply (sq_le_sq₀ (mul_nonneg (add_nonneg (w n) ht.le) (norm_nonneg _)) (mul_nonneg (add_nonneg (w n) zero_le_one) (norm_nonneg _))).2
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hu
    intro n
    unfold energy
    apply pow_le_pow_left₀ (norm_nonneg _) _
    nlinarith [mul_nonneg (w n) (norm_nonneg (u n))]
private lemma nsq (s : ℝ) (u : ℤ → ℂ) : N s u ^ 2 = ∑' n, energy s u n := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
private lemma nn (s : ℝ) (u : ℤ → ℂ) : 0 ≤ N s u := Real.sqrt_nonneg _

theorem OMA.solution : type_of% @OMA.S_mo_244952.main := by
  intro t ht ht'
  have w (n : ℤ) : 0 ≤ wt n := sq_nonneg _
  have sharp (u : ℤ → ℂ) (hu : H2 u) : t * N 1 u ≤ N t u := by
    apply (sq_le_sq₀ (mul_nonneg ht.le (nn 1 u)) (nn t u)).1
    rw [mul_pow,nsq,nsq,← tsum_mul_left]
    apply (hu.mul_left (t^2)).tsum_le_tsum _ (bounds ht ht' hu).1
    intro n
    unfold energy
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg ht.le (mul_nonneg (by linarith [w n]) (norm_nonneg _)))
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (w n)) (norm_nonneg (u n))]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hs,hw⟩ := bounds ht ht' hu
    have h := hu.tsum_le_tsum (g := fun n => 2 * (‖u n‖^2 + energy t u n)) (fun n => by
      unfold energy
      have a := mul_nonneg (w n) (norm_nonneg (u n))
      have b := mul_nonneg ht.le (norm_nonneg (u n))
      nlinarith [sq_nonneg (wt n * ‖u n‖ - ‖u n‖), mul_nonneg a b, sq_nonneg (t * ‖u n‖)]) ((hw.add hs).mul_left 2)
    rw [tsum_mul_left, hw.tsum_add hs, ← nsq, ← nsq] at h
    have hw2 : weakNorm u ^ 2 = ∑' n, ‖u n‖^2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    rw [← hw2] at h
    have a : 0 ≤ weakNorm u := Real.sqrt_nonneg _
    have b := nn t u
    apply (sq_le_sq₀ (nn 1 u) (mul_nonneg (by norm_num) (add_nonneg a b))).1
    nlinarith [mul_nonneg a b, sq_nonneg (weakNorm u), sq_nonneg (N t u)]
  · intro u hu hz
    funext n
    have h := (bounds ht ht' hu).1.le_tsum n (fun k _ => sq_nonneg _)
    rw [← nsq,hz] at h
    unfold energy at h
    have hn : (wt n+t)*‖u n‖ = 0 := by nlinarith
    exact norm_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by linarith [w n]))
  · intro K
    constructor
    · intro h
      let u : ℤ → ℂ := fun n => if n = 0 then 1 else 0
      have e (s : ℝ) : energy s u = fun n => if n = 0 then s^2 else 0 := by
        funext n
        by_cases hn : n = 0 <;> simp [energy,u,hn,wt]
      have hu : H2 u := by
        unfold H2
        rw [e]
        exact (hasSum_ite_eq (0:ℤ) ((1:ℝ)^2)).summable
      have normu (s : ℝ) : N s u = |s| := by simp [N,e,Real.sqrt_sq_eq_abs]
      have hh := h u hu
      rw [normu,normu,abs_of_pos ht,abs_one] at hh
      exact (div_le_iff₀ ht).mpr hh
    · intro h u hu
      have hh := sharp u hu
      have hk := (div_le_iff₀ ht).mp h
      have hn := nn 1 u
      have hK : 0 ≤ K := by by_contra! hn; nlinarith [mul_neg_of_neg_of_pos hn ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hK, mul_nonneg (sub_nonneg.mpr hk) hn]
