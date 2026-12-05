import OMAStatements.S_mo_270592
import Mathlib

namespace OMA.W256a
open NormedSpace

theorem key {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (T : 𝔸 →L[ℝ] 𝔸) (B : 𝔸) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (T ^ k) B) ((exp T) B) := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ 𝔸 B)
  simpa using h

theorem expL {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) : (exp (ContinuousLinearMap.mul ℝ 𝔸 A)) B = exp A * B := by
  have h1 := key (ContinuousLinearMap.mul ℝ 𝔸 A) B
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_right B
  have hp : ∀ k : ℕ, ((ContinuousLinearMap.mul ℝ 𝔸 A) ^ k) B = A ^ k * B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih]; simp [pow_succ', mul_assoc]
  simp only [hp] at h1
  simp only [smul_mul_assoc] at h2
  exact h1.unique h2

theorem expR {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) : (exp ((ContinuousLinearMap.mul ℝ 𝔸).flip A)) B = B * exp A := by
  have h1 := key ((ContinuousLinearMap.mul ℝ 𝔸).flip A) B
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_left B
  have hp : ∀ k : ℕ, (((ContinuousLinearMap.mul ℝ 𝔸).flip A) ^ k) B = B * A ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih]; simp [pow_succ, mul_assoc]
  simp only [hp] at h1
  simp only [mul_smul_comm] at h2
  exact h1.unique h2

end OMA.W256a

open NormedSpace in
theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  set R := (ContinuousLinearMap.mul ℝ 𝔸).flip A
  set Lm := ContinuousLinearMap.mul ℝ 𝔸 A
  have hc : Commute R Lm := by
    ext x
    simp [R, Lm, mul_assoc]
  have hL : ∀ k : ℕ, (fun X => X * A + A * X)^[k] B = ((R + Lm) ^ k) B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', ContinuousLinearMap.mul_apply]
      simp [R, Lm]
  have h := OMA.W256a.key (R + Lm) B
  simp only [← hL] at h
  convert h using 1
  letI : NormedAlgebra ℚ (𝔸 →L[ℝ] 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [exp_add_of_commute hc, ContinuousLinearMap.mul_apply, OMA.W256a.expL, OMA.W256a.expR]
