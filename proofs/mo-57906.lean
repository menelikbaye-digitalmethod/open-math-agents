import OMAStatements.S_mo_57906
import Mathlib

open scoped BigOperators
open Matrix

private theorem trace_sq {m k : Type*} [Fintype m] [Fintype k]
    (X : Matrix m k ℝ) : (∑ i, ∑ j, (X i j)^2) = (X * Xᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

private theorem perm_center (n : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ) / n)
    let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => if σ i = j then 1 else 0)
    (1 - J) * R * (1 - J) = R - J := by
  dsimp only
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ => (1 : ℝ) / n)
  set R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => if σ i = j then 1 else 0)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hJR : J * R = J := by
    ext i j
    have heq (k : Fin n) : σ k = j ↔ k = σ.symm j := by
      constructor
      · intro h
        rw [← h, σ.symm_apply_apply]
      · rintro rfl
        exact σ.apply_symm_apply _
    simp [J, R, Matrix.mul_apply, mul_ite, heq]
  have hRJ : R * J = J := by
    ext i j
    simp [J, R, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq]
  have hJJ : J * J = J := by
    ext i j
    simp [J, Matrix.mul_apply, nsmul_eq_mul, div_eq_mul_inv]
    field_simp
  calc
    (1 - J) * R * (1 - J) = (R - J * R) * (1 - J) := by
      rw [sub_mul, one_mul]
    _ = (R - J) * (1 - J) := by rw [hJR]
    _ = R - J := by simp only [sub_mul, mul_sub, mul_one, hRJ, hJJ, sub_self, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_57906.main := by
  intro n hn f c U P hU hP R B fourier
  let A := ∑ σ, f σ • R σ
  let F := Uᵀ * A * U
  have hF : F = ∑ σ, f σ • (Uᵀ * R σ * U) := by
    simp [F, A, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hB : U * F * Uᵀ = B := by
    have hPA : U * F * Uᵀ = P * A * P := by
      calc
        U * F * Uᵀ = (U * Uᵀ) * A * (U * Uᵀ) := by simp [F, Matrix.mul_assoc]
        _ = P * A * P := by rw [hP]
    rw [hPA]
    have hcenter (σ : Equiv.Perm (Fin n)) : P * R σ * P = R σ - Matrix.of (fun _ _ => (1 : ℝ) / n) := perm_center n hn σ
    simp only [A, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hcenter]
    ext i j
    simp [B, R, Matrix.sum_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, div_eq_mul_inv]
  have hnorm : (∑ i, ∑ j, (B i j)^2) = ∑ a, ∑ b, (F a b)^2 := by
    rw [trace_sq, trace_sq, ← hB]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hprod : (U * F * Uᵀ) * (U * (Fᵀ * Uᵀ)) = U * (F * Fᵀ) * Uᵀ := by
      calc
        (U * F * Uᵀ) * (U * (Fᵀ * Uᵀ)) = U * F * (Uᵀ * U) * (Fᵀ * Uᵀ) := by
          simp only [Matrix.mul_assoc]
        _ = U * (F * Fᵀ) * Uᵀ := by
          rw [hU]
          simp only [Matrix.one_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]
  rw [hnorm]
  change (∑ a, ∑ b, ((c • ∑ σ, f σ • (Uᵀ * R σ * U)) a b)^2) = _
  rw [← hF]
  simp [mul_pow, Finset.mul_sum]
