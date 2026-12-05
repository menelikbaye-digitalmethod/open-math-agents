import OMAStatements.S_mo_443412
import Mathlib
open Polynomial OMA.S_mo_443412
private lemma mul2 (p q : ℚ[X]) (hp : OnCusp p) (hq : OnCusp q) (hz : q.coeff 0 = 0) : (p*q).coeff 2 = p.coeff 0 * q.coeff 2 := by
  unfold OnCusp at *
  rw [coeff_mul]
  have he : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [he]
  norm_num [Finset.sum_range_succ, hp, hq, hz]
private lemma mul3 (p q : ℚ[X]) (hp : OnCusp p) (hq : OnCusp q) (hz : q.coeff 0 = 0) : (p*q).coeff 3 = p.coeff 0 * q.coeff 3 := by
  unfold OnCusp at *
  rw [coeff_mul]
  have he : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [he]
  norm_num [Finset.sum_range_succ, hp, hq, hz]
theorem OMA.solution : type_of% @OMA.S_mo_443412.main := by
  rintro ⟨f,hf,hz,_,H⟩
  have hc (n : ℕ) (hn : 1 < n) : OnCusp ((X : ℚ[X])^n) := by simp [OnCusp, coeff_X_pow, Nat.ne_of_lt hn]
  obtain ⟨s,h,hs,hs0,hh,e⟩ := H (X^2) (hc 2 (by decide)) (by simp [coeff_X_pow])
  obtain ⟨u,v,hu,hu0,hv,d⟩ := H (X^3) (hc 3 (by decide)) (by simp [coeff_X_pow])
  have A := congrArg (fun p : ℚ[X] => p.coeff 2) e
  have B := congrArg (fun p : ℚ[X] => p.coeff 2) d
  have C := congrArg (fun p : ℚ[X] => p.coeff 3) d
  simp [mul2, mul3, hs, hu, hv, hh, hf, hz, hc, coeff_X_pow] at A B C
  rcases B with b | b
  · simp [b] at C
    exact hu0 C
  · simp [b] at A
    exact hs0 A
