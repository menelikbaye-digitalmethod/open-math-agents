import OMAStatements.S_mo_495545
import Mathlib

namespace Mo495545Proof

open Finset Matrix

private def mat (T : ℕ → ℕ → ℤ) (N k : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => T (i + k) (j + k)

private def D (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.diagonal fun i => (-1 : ℤ) ^ (i : ℕ)

private lemma D_mul_D (N : ℕ) : D N * D N = 1 := by
  rw [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma mat_succ {T : ℕ → ℕ → ℤ} (hlt : ∀ n k, n < k → T n k = 0)
    (hrec : ∀ n k, T (n + 1) (k + 1) = ∑ i ∈ range (n + 1), T n i * T i k) (N k : ℕ) :
    mat T N (k + 1) = mat T N k * mat T N k := by
  ext i j
  simp only [mat, of_apply, mul_apply]
  rw [show (i : ℕ) + (k + 1) = (i + k) + 1 by omega,
    show (j : ℕ) + (k + 1) = (j + k) + 1 by omega, hrec,
    show (i : ℕ) + k + 1 = k + (i + 1) by omega, sum_range_add]
  have hz : ∑ r ∈ range k, T (i + k) r * T r (j + k) = 0 :=
    sum_eq_zero fun r hr => by rw [hlt r (j + k) (by have := mem_range.mp hr; omega), mul_zero]
  rw [hz, zero_add, Fin.sum_univ_eq_sum_range (fun r => T (i + k) (r + k) * T (r + k) (j + k))]
  have hcomm : ∑ r ∈ range (i + 1), T (i + k) (k + r) * T (k + r) (j + k) =
      ∑ r ∈ range (i + 1), T (i + k) (r + k) * T (r + k) (j + k) :=
    sum_congr rfl fun r _ => by rw [add_comm k r]
  rw [hcomm]
  refine sum_subset (range_mono (by omega)) fun r hr hnr => ?_
  rw [mem_range] at hr hnr
  rw [hlt (i + k) (r + k) (by omega), zero_mul]

private lemma mat_eq_pow {T : ℕ → ℕ → ℤ} (hlt : ∀ n k, n < k → T n k = 0)
    (hrec : ∀ n k, T (n + 1) (k + 1) = ∑ i ∈ range (n + 1), T n i * T i k) (N k : ℕ) :
    mat T N k = (mat T N 0) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [mat_succ hlt hrec, ih, pow_succ, pow_mul, sq]

private lemma mat_mul_conj {T : ℕ → ℕ → ℤ} (h0 : ∀ n, T n 0 = 1)
    (hlt : ∀ n k, n < k → T n k = 0)
    (hrec : ∀ n k, T (n + 1) (k + 1) = ∑ i ∈ range (n + 1), T n i * T i k) :
    ∀ N, mat T N 0 * (D N * mat T N 0 * D N) = 1 := by
  intro N
  induction N with
  | zero => ext i; exact i.elim0
  | succ N ih =>
    let A := mat T N 0
    let S := D N * A * D N
    have hAS : A * S = 1 := ih
    have hA1 : mat T N 1 = A * A := mat_succ hlt hrec N 0
    have hent : ∀ (M : ℕ) (i j : Fin M),
        (D M * mat T M 0 * D M) i j = (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * T i j := fun M i j => by
      simp [D, mat, Matrix.mul_diagonal, Matrix.diagonal_mul, pow_add]; ring
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [hent (N + 1)]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero]
      have hz : ∑ r : Fin N, mat T (N + 1) 0 0 r.succ *
          ((-1 : ℤ) ^ ((r.succ : ℕ) + 0) * T r.succ 0) = 0 :=
        sum_eq_zero fun r _ => by simp [mat, hlt 0 (r + 1) (by omega)]
      rw [hz, add_zero]
      simp [mat, h0]
    · simp only [Matrix.one_apply, (Fin.succ_ne_zero j').symm, ↓reduceIte]
      refine sum_eq_zero fun r _ => ?_
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [mat, hlt 0 (j' + 1) (by omega)]
      · simp [mat, hlt 0 (r' + 1) (by omega)]
    · rw [Fin.sum_univ_succ]
      simp only [Matrix.one_apply, Fin.succ_ne_zero, ↓reduceIte, mat, of_apply,
        Fin.val_zero, Fin.val_succ, add_zero, h0, pow_zero, mul_one]
      let z : Fin N := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i'.isLt⟩
      have hsum : ∑ r : Fin N, T (i' + 1) (r + 1) * (-1 : ℤ) ^ (r + 1 : ℕ) =
          -((A * A * S) i' z) := by
        rw [Matrix.mul_apply, ← sum_neg_distrib]
        refine sum_congr rfl fun r _ => ?_
        have h1 : T (i' + 1) (r + 1) = (A * A) i' r := by
          have := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M i' r) hA1
          simpa [mat] using this
        dsimp only [S]
        rw [h1, hent N r z]
        simp only [z, add_zero, h0, mul_one, pow_succ]
        ring
      rw [hsum, Matrix.mul_assoc, hAS, Matrix.mul_one]
      simp [A, mat, z, h0]
    · rw [Fin.sum_univ_succ]
      have hz : mat T (N + 1) 0 i'.succ 0 *
          ((-1 : ℤ) ^ (((0 : Fin (N + 1)) : ℕ) + (j'.succ : ℕ)) * T ((0 : Fin (N + 1)) : ℕ) j'.succ) = 0 := by
        simp [hlt 0 (j' + 1) (by omega)]
      rw [hz, zero_add]
      have hsq : (A * A) * (D N * (A * A) * D N) = 1 := by
        calc (A * A) * (D N * (A * A) * D N)
            = A * (A * (D N * A * (D N * D N) * A * D N)) := by
                rw [D_mul_D]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = A * ((A * S) * S) := by simp only [S, Matrix.mul_assoc]
          _ = 1 := by rw [hAS, Matrix.one_mul, hAS]
      have hval := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M i' j') hsq
      rw [← hA1, Matrix.mul_apply] at hval
      simp only [Matrix.one_apply, Fin.succ_inj] at hval ⊢
      rw [← hval]
      refine sum_congr rfl fun r _ => ?_
      simp only [mat, of_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.val_succ,
        add_zero]
      have hpow : (-1 : ℤ) ^ ((r : ℕ) + 1 + (j' + 1)) = (-1 : ℤ) ^ (r : ℕ) * (-1 : ℤ) ^ (j' : ℕ) := by
        rw [← pow_add, show (r : ℕ) + 1 + (j' + 1) = ((r : ℕ) + j') + 2 by omega, pow_add]; norm_num
      rw [hpow]; ring

private lemma pow_zero_zero {T : ℕ → ℕ → ℤ} (h0 : ∀ n, T n 0 = 1)
    (hlt : ∀ n k, n < k → T n k = 0) (N p : ℕ) :
    ((mat T (N + 1) 0) ^ p) 0 0 = 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_succ]
    have hz : ∑ r : Fin N, mat T (N + 1) 0 0 r.succ * ((mat T (N + 1) 0) ^ p) r.succ 0 = 0 :=
      sum_eq_zero fun r _ => by simp [mat, hlt 0 (r + 1) (by omega)]
    rw [hz, add_zero, ih]
    simp [mat, h0]

private lemma diff_mulVec_shift {T : ℕ → ℕ → ℤ} (h0 : ∀ n, T n 0 = 1)
    (hlt : ∀ n k, n < k → T n k = 0)
    (hrec : ∀ n k, T (n + 1) (k + 1) = ∑ i ∈ range (n + 1), T n i * T i k) (m p : ℕ) :
    let N := m + 1
    let A := mat T N 0
    let S := D N * A * D N
    let e0 : Fin N → ℤ := fun i => if i = 0 then 1 else 0
    let v : ℕ → Fin N → ℤ := fun q i => ((mat T (N + 1) 0) ^ q) i.succ 0
    (A - S) *ᵥ v p = (A ^ (2 * p) - 1) *ᵥ e0 := by
  intro N A S e0 v
  have hAS : A * S = 1 := mat_mul_conj h0 hlt hrec N
  have hSA : S * A = 1 := by
    calc S * A = D N * (A * S) * D N := by
            simp only [S, Matrix.mul_assoc, D_mul_D, Matrix.mul_one]
      _ = 1 := by rw [hAS, Matrix.mul_one, D_mul_D]
  have hAe0 : ∀ i : Fin N, (A *ᵥ e0) i = 1 := fun i => by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp [e0, A, mat, h0, Fin.succ_ne_zero]
  have hv_succ : ∀ q, v (q + 1) = A *ᵥ e0 + (A * A) *ᵥ v q := fun q => by
    ext i
    rw [Pi.add_apply, hAe0]
    simp only [v, pow_succ', Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
    rw [pow_zero_zero h0 hlt N q]
    simp only [mat, of_apply, Fin.val_succ, Fin.val_zero, add_zero, h0, mul_one]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M i r) (mat_succ hlt hrec N 0)
    simp only [A, mat, of_apply, add_zero, Matrix.mul_apply] at h1 ⊢
    rw [h1]
  induction p with
  | zero =>
    have hv0 : v 0 = 0 := by ext i; simp [v]
    simp [hv0]
  | succ p ih =>
    have hcomm : (A - S) * (A * A) = (A * A) * (A - S) := by
      rw [sub_mul, mul_sub, ← Matrix.mul_assoc S A A, hSA, Matrix.one_mul,
        Matrix.mul_assoc A A S, hAS, Matrix.mul_one, Matrix.mul_assoc]
    rw [hv_succ, Matrix.mulVec_add, Matrix.mulVec_mulVec (v p) (A - S) (A * A), hcomm,
      ← Matrix.mulVec_mulVec (v p) (A * A) (A - S), ih,
      Matrix.mulVec_mulVec e0 (A - S) A, Matrix.mulVec_mulVec e0 (A * A), ← Matrix.add_mulVec]
    congr 1
    calc (A - S) * A + A * A * (A ^ (2 * p) - 1)
        = (A * A - S * A) + (A * A * A ^ (2 * p) - A * A) := by
            simp only [sub_mul, mul_sub, Matrix.mul_one]
      _ = A * A * A ^ (2 * p) - 1 := by rw [hSA]; abel
      _ = A ^ (2 * (p + 1)) - 1 := by
            rw [show 2 * (p + 1) = 2 + 2 * p by omega, pow_add, sq]

end Mo495545Proof

open Finset Matrix Mo495545Proof in
theorem OMA.solution : type_of% @OMA.S_mo_495545.main := by
  intro T h0 hlt hrec n k hk0 hkn
  let m := n - k
  let N := m + 1
  let p := 2 ^ (k - 1)
  have h2p : 2 * p = 2 ^ k := by
    dsimp [p]; rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hvec := congrFun (diff_mulVec_shift h0 hlt hrec m p) (Fin.last m)
  have hne0 : (Fin.last m : Fin N) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [m] at this; omega
  have hrhs : ((mat T N 0 ^ (2 * p) - 1) *ᵥ fun i : Fin N => if i = 0 then (1 : ℤ) else 0)
      (Fin.last m) = T n k := by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, if_neg hne0, sub_zero, h2p,
      ← mat_eq_pow hlt hrec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp [mat, m, show n - k + k = n by omega]
  rw [hrhs] at hvec
  rw [← hvec, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hlast : (mat T N 0 - D N * mat T N 0 * D N) (Fin.last m) (Fin.last m) = 0 := by
    simp only [Matrix.sub_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.val_last]
    have h1 : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination -mat T N 0 (Fin.last m) (Fin.last m) * h1
  rw [hlast, zero_mul, add_zero]
  rw [show ∑ i ∈ range (n - k), T (n - k) i * T (k + i) (k - 1) * (1 + (-1 : ℤ) ^ (n + k + i + 1)) =
      ∑ i : Fin m, T m i * T (k + i) (k - 1) * (1 + (-1 : ℤ) ^ (n + k + i + 1)) from
    (Fin.sum_univ_eq_sum_range _ m).symm]
  refine sum_congr rfl fun i _ => ?_
  have hBp : (mat T (N + 1) 0 ^ p) i.castSucc.succ 0 = T (k + i) (k - 1) := by
    dsimp [p]; rw [← mat_eq_pow hlt hrec]
    simp only [mat, of_apply, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, zero_add]
    congr 1; omega
  change (mat T N 0 - D N * mat T N 0 * D N) (Fin.last m) i.castSucc *
      (mat T (N + 1) 0 ^ p) i.castSucc.succ 0 = _
  rw [hBp]
  simp only [Matrix.sub_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul, mat, of_apply,
    Fin.val_last, Fin.val_castSucc, add_zero]
  have hsign : (-1 : ℤ) ^ (n + k + (i : ℕ) + 1) = -((-1 : ℤ) ^ m * (-1 : ℤ) ^ (i : ℕ)) := by
    rw [← pow_add, show n + k + (i : ℕ) + 1 = (m + (i : ℕ)) + 2 * k + 1 by omega, pow_add, pow_add, pow_mul]
    norm_num
  rw [hsign]; ring
