import OMAStatements.S_mo_371118
import Mathlib

open Matrix Polynomial OMA.S_mo_371118
open scoped BigOperators

private def embed (r s : ℕ) : Matrix (Fin r × Fin s) (Fin r) ℚ :=
  fun u i => if u.1 = i then 1 else 0

private def toOtherParts (r s : ℕ) : Matrix (Fin r) (Fin r × Fin s) ℚ :=
  fun i u => if i ≠ u.1 then 1 else 0

private def reduced (r s : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.vecMulVec (fun _ => (s : ℚ)) (fun _ => 1) - Matrix.scalar (Fin r) (s : ℚ)

private theorem factor_matrix (r s : ℕ) : embed r s * toOtherParts r s = A r s := by
  ext u v
  rw [Matrix.mul_apply, A, SimpleGraph.adjMatrix_apply]
  change (∑ i : Fin r, (if u.1 = i then (1 : ℚ) else 0) *
    (if i ≠ v.1 then 1 else 0)) = (if u.1 ≠ v.1 then 1 else 0)
  rw [Finset.sum_eq_single u.1]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · simp

private theorem factor_reversed (r s : ℕ) : toOtherParts r s * embed r s = reduced r s := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ k : Fin r, ∑ _ : Fin s, (if i ≠ k then (1 : ℚ) else 0) *
    (if k = j then 1 else 0)) = _
  rw [Finset.sum_eq_single j]
  · rw [reduced, Matrix.sub_apply, Matrix.scalar_apply]
    by_cases hij : i = j
    · subst j
      simp [Matrix.vecMulVec]
    · simp [Matrix.vecMulVec, hij]
  · intro k _ hk
    simp [hk]
  · simp

private theorem reduced_charpoly (r s : ℕ) (hr : 0 < r) :
    (reduced r s).charpoly = (X + C (s : ℚ)) ^ (r - 1) *
      (X - C ((s : ℚ) * ((r : ℚ) - 1))) := by
  rw [reduced, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec]
  have hdot : (fun _ : Fin r => (s : ℚ)) ⬝ᵥ (fun _ => 1) = (s : ℚ) * (r : ℚ) := by
    simp [dotProduct, nsmul_eq_mul, mul_comm]
  rw [hdot]
  simp only [Fintype.card_fin, Polynomial.smul_eq_C_mul, Polynomial.sub_comp,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp]
  let Z : ℚ[X] := X + C (s : ℚ)
  change Z ^ r - C ((s : ℚ) * (r : ℚ)) * Z ^ (r - 1) =
    Z ^ (r - 1) * (X - C ((s : ℚ) * ((r : ℚ) - 1)))
  have hp : Z ^ r = Z ^ (r - 1) * Z := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp]
  simp only [Z, map_mul, map_sub, map_one]
  ring

private theorem factored_power {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℚ) (V : Matrix n m ℚ) (k : ℕ) :
    (U * V) ^ (k + 1) = U * (V * U) ^ k * V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

private theorem factored_trace {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℚ) (V : Matrix n m ℚ) (k : ℕ) :
    ((U * V) ^ (k + 1)).trace = ((V * U) ^ (k + 1)).trace := by
  rw [factored_power, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

private def allOnes (r : ℕ) : Matrix (Fin r) (Fin r) ℚ := fun _ _ => 1

private theorem reduced_trace (r s : ℕ) (hr : 0 < r) (k : ℕ) :
    ((reduced r s) ^ k).trace = ((s : ℚ) * ((r : ℚ) - 1)) ^ k +
      ((r : ℚ) - 1) * (-(s : ℚ)) ^ k := by
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  let B := reduced r s
  let J := allOnes r
  let P : Matrix (Fin r) (Fin r) ℚ := (1 / (r : ℚ)) • J
  let eigTop : ℚ := (s : ℚ) * ((r : ℚ) - 1)
  let eigOther : ℚ := -(s : ℚ)
  have hB : B = (s : ℚ) • J - (s : ℚ) • 1 := by
    ext i j
    dsimp only [B, reduced]
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.scalar_apply]
    by_cases hij : i = j
    · subst j
      simp [J, allOnes, Matrix.vecMulVec]
    · simp [J, allOnes, Matrix.vecMulVec, hij, Matrix.one_apply_ne hij]
  have hJJ : J * J = (r : ℚ) • J := by
    ext i j
    simp [J, allOnes, Matrix.mul_apply]
  have hJP : J * P = J := by
    change J * ((1 / (r : ℚ)) • J) = J
    rw [Matrix.mul_smul, hJJ, smul_smul]
    rw [show (1 / (r : ℚ)) * (r : ℚ) = 1 by field_simp, one_smul]
  have hJ : J = (r : ℚ) • P := by
    change J = (r : ℚ) • ((1 / (r : ℚ)) • J)
    rw [smul_smul, show (r : ℚ) * (1 / (r : ℚ)) = 1 by field_simp, one_smul]
  have hP : B * P = eigTop • P := by
    rw [hB, sub_mul, Matrix.smul_mul, Matrix.smul_mul, hJP, one_mul, hJ, smul_smul, ← sub_smul]
    congr 1
    dsimp [eigTop]
    ring
  have hQ : B * (1 - P) = eigOther • (1 - P) := by
    rw [mul_sub, mul_one, hP, hB, hJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eigTop, eigOther]
    ring
  have hpow (k : ℕ) : B ^ k = (eigTop ^ k) • P + (eigOther ^ k) • (1 - P) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, mul_add, Matrix.mul_smul B (eigTop ^ k) P,
        Matrix.mul_smul B (eigOther ^ k) (1 - P), hP, hQ]
      simp only [pow_succ, P, smul_smul, mul_assoc]
  have hTraceJ : J.trace = (r : ℚ) := by simp [J, allOnes, Matrix.trace]
  have hTraceP : P.trace = 1 := by
    change Matrix.trace ((1 / (r : ℚ)) • J) = 1
    rw [Matrix.trace_smul, hTraceJ, smul_eq_mul]
    field_simp
  change (B ^ k).trace = eigTop ^ k + ((r : ℚ) - 1) * eigOther ^ k
  rw [hpow, Matrix.trace_add, Matrix.trace_smul (eigTop ^ k) P,
    Matrix.trace_smul (eigOther ^ k) (1 - P), Matrix.trace_sub, hTraceP, Matrix.trace_one]
  simp [smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_371118.main := by
  intro r s hr hs
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin r × Fin s) := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ s by omega)
  constructor
  · rw [← factor_matrix, Matrix.charpoly_mul_comm_of_le (embed r s) (toOtherParts r s) hcard,
      factor_reversed, reduced_charpoly r s (by omega)]
    simp [mul_assoc]
  · intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [← factor_matrix, factored_trace, factor_reversed]
      exact reduced_trace r s (by omega) (k + 1)
