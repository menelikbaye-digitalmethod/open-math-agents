import OMAStatements.S_mo_468427
import Mathlib

open ArithmeticFunction LSeries

theorem OMA.pow468427 (s : ℂ) (hs : 2 < s.re) :
    LSeriesHasSum (fun n : ℕ => (((ArithmeticFunction.pow 1 : ArithmeticFunction ℕ) n : ℕ) : ℂ)) s
      (riemannZeta (s - 1)) := by
  have h := LSeriesHasSum_one (s := s - 1) (by simp; linarith)
  unfold LSeriesHasSum at h ⊢
  convert h using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn, term_of_ne_zero hn]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [pow_apply, hn, and_false, if_false, pow_one, Pi.one_apply]
    rw [Complex.cpow_sub _ _ hn', Complex.cpow_one]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hz : LSeriesHasSum (fun n : ℕ => (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℕ) : ℂ))
      s (riemannZeta s) := LSeriesHasSum_zeta (by linarith)
  have hc := hz.convolution (OMA.pow468427 s hs)
  have hconv : LSeries.convolution
      (fun n : ℕ => (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℕ) : ℂ))
      (fun n : ℕ => (((ArithmeticFunction.pow 1 : ArithmeticFunction ℕ) n : ℕ) : ℂ)) =
      fun n : ℕ => ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := by
    rw [convolution_def]
    funext n
    rw [← zeta_mul_pow_eq_sigma, mul_apply]
    push_cast
    rfl
  rw [hconv] at hc
  rw [← hc.tsum_eq]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn]
