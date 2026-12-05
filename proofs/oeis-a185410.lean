import OMAStatements.S_oeis_a185410

-- Problem: A185410: A decomposition of the double factorials A001147.
-- Upstream: statements/oeis-a185410.lean (declaration OMA.S_oeis_a185410.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Proof outline. Write A for A112857 and c_m(n) = (A^m)(n,0), so that entry (n,0) of
(I - xA)^(-1) is the power series V_n = sum_m c_m(n) x^m.

1. Since column k+1 of A is x/(1-2x) times column k, every power satisfies
   (A^m)(n+1,k+1) = 2m (A^m)(n,k+1) + (A^m)(n,k)   (`P_rec`, induction on m).
2. Column 0 of A is all ones, so c_{m+1}(n) is the n-th row sum of A^m, and step 1 gives
   c_{m+1}(n+1) = (2m+1) c_{m+1}(n) + c_m(n+1) - 2m c_m(n)   (`P_col`).
3. In terms of V_n this reads (1-x) V_{n+1} = 2x(1-x) V_n' - V_n for n >= 1 (`V_rec`).
4. The recurrence of A185410 reads R_{n+1} = (1+2nx) R_n + 2x(1-x) R_n' (`Rp_rec`).
5. Induction on n >= 1 gives x R_n = (1-x)^(n+1) V_n: differentiate the induction hypothesis and
   combine with 3 and 4 (`key`). The base case is V_1 = sum_m m x^m.
-/

namespace OMA.P185410
open OMA.S_oeis_a185410
open PowerSeries Finset

lemma T_zero_of_lt : ∀ n k : ℕ, n < k → T n k = 0
  | 0, 0, h => absurd h (lt_irrefl _)
  | 0, _ + 1, _ => by rw [T]
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      rw [T, T_zero_of_lt n (k + 1) (by omega), T_zero_of_lt n k (by omega)]; ring

lemma T_one_succ (k : ℕ) : T 1 (k + 1) = 0 := by
  cases k <;> simp [T]

lemma A_zero_of_lt : ∀ n k : ℕ, n < k → A n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => by rw [A]
  | n + 1, k + 1, h => by
      rw [A, A_zero_of_lt n (k + 1) (by omega), A_zero_of_lt n k (by omega)]; ring

lemma A_col0 (j : ℕ) : A j 0 = 1 := by cases j <;> rw [A]

lemma A_succ (j k : ℕ) : (A (j + 1) (k + 1) : ℚ) = 2 * A j (k + 1) + A j k := by
  rw [A]; push_cast; ring

/-- Entries of the powers of the infinite matrix A. -/
def P : ℕ → ℕ → ℕ → ℚ
  | 0, n, k => if n = k then 1 else 0
  | m + 1, n, k => ∑ j ∈ range (n + 1), P m n j * (A j k : ℚ)

lemma P_zero (n k : ℕ) : P 0 n k = if n = k then 1 else 0 := by rw [P]

lemma P_succ (m n k : ℕ) : P (m + 1) n k = ∑ j ∈ range (n + 1), P m n j * (A j k : ℚ) := by
  rw [P]

lemma P_zero_of_lt (m : ℕ) : ∀ n k : ℕ, n < k → P m n k = 0 := by
  induction m with
  | zero => intro n k h; rw [P_zero, if_neg (by omega)]
  | succ m ih =>
    intro n k h
    rw [P_succ]
    apply Finset.sum_eq_zero
    intro j hj
    rw [A_zero_of_lt j k (by have := Finset.mem_range.mp hj; omega)]
    simp

lemma P_succ_ext (m n k N : ℕ) (h : n < N) :
    P (m + 1) n k = ∑ j ∈ range N, P m n j * (A j k : ℚ) := by
  rw [P_succ]
  apply Finset.sum_subset
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j _ hj
    rw [P_zero_of_lt m n j (by rw [Finset.mem_range] at hj; omega)]
    simp

lemma P_rec (m : ℕ) : ∀ n k : ℕ,
    P m (n + 1) (k + 1) = 2 * (m : ℚ) * P m n (k + 1) + P m n k := by
  induction m with
  | zero => intro n k; simp [P_zero]
  | succ m ih =>
    intro n k
    have e1 : P (m + 1) (n + 1) (k + 1)
        = ∑ j ∈ range (n + 1), P m (n + 1) (j + 1) * (A (j + 1) (k + 1) : ℚ) := by
      rw [P_succ, Finset.sum_range_succ']; simp [A]
    have e2 : P (m + 1) n (k + 1)
        = ∑ j ∈ range (n + 1), P m n (j + 1) * (A (j + 1) (k + 1) : ℚ) := by
      rw [P_succ_ext m n (k + 1) (n + 1 + 1) (by omega), Finset.sum_range_succ']; simp [A]
    have e3 := P_succ m n (k + 1)
    have e4 := P_succ m n k
    have h : ∀ j, P m (n + 1) (j + 1) * (A (j + 1) (k + 1) : ℚ)
        = 2 * (m : ℚ) * (P m n (j + 1) * (A (j + 1) (k + 1) : ℚ))
          + 2 * (P m n j * (A j (k + 1) : ℚ)) + P m n j * (A j k : ℚ) := by
      intro j; rw [ih, A_succ]; ring
    rw [e1]
    simp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← e2, ← e3, ← e4]
    push_cast; ring

lemma P_col (m n : ℕ) :
    P (m + 1) (n + 1) 0
      = (2 * (m : ℚ) + 1) * P (m + 1) n 0 + P m (n + 1) 0 - 2 * (m : ℚ) * P m n 0 := by
  have s1 : P (m + 1) n 0 = ∑ j ∈ range (n + 1), P m n j := by
    rw [P_succ]; simp [A_col0]
  have s2 : P (m + 1) (n + 1) 0
      = P m (n + 1) 0 + ∑ j ∈ range (n + 1), P m (n + 1) (j + 1) := by
    rw [P_succ, Finset.sum_range_succ']; simp [A_col0]; ring
  have s3 : ∑ j ∈ range (n + 1), P m n (j + 1) = (∑ j ∈ range (n + 1), P m n j) - P m n 0 := by
    have h := Finset.sum_range_succ' (fun j => P m n j) (n + 1)
    have h' := Finset.sum_range_succ (fun j => P m n j) (n + 1)
    rw [P_zero_of_lt m n (n + 1) (by omega)] at h'
    linarith
  rw [s2, s1]
  simp only [P_rec]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, s3]
  ring

lemma P_row0 (m : ℕ) : P m 0 0 = 1 := by
  induction m with
  | zero => simp [P_zero]
  | succ m ih => rw [P_succ]; simp [ih, A_col0]

lemma P_row1 (m : ℕ) : P m 1 0 = (m : ℚ) := by
  induction m with
  | zero => simp [P_zero]
  | succ m ih =>
    have h := P_col m 0
    simp only [zero_add] at h
    rw [P_row0, P_row0, ih] at h
    rw [h]; push_cast; ring

/-- The N x N top left block of A. -/
def M (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j => (A i j : ℚ)

lemma M_pow (N m : ℕ) (i : Fin N) : ∀ j : Fin N, (M N ^ m) i j = P m i j := by
  induction m with
  | zero => intro j; rw [pow_zero, P_zero, Matrix.one_apply]; simp [Fin.ext_iff]
  | succ m ih =>
    intro j
    rw [pow_succ, Matrix.mul_apply, P_succ_ext m i j N i.2,
      ← Fin.sum_univ_eq_sum_range (fun l => P m i l * (A l j : ℚ)) N]
    apply Finset.sum_congr rfl
    intro l _
    rw [ih]; rfl

lemma inv_entry (N : ℕ) (i j : Fin N) :
    (((1 : Matrix (Fin N) (Fin N) (PowerSeries ℚ))
        - (PowerSeries.X : PowerSeries ℚ) •
            Matrix.of (fun i j : Fin N => PowerSeries.C (A i j : ℚ)))⁻¹) i j
      = PowerSeries.mk (fun m => P m i j) := by
  have key : (Matrix.of fun a b : Fin N => (PowerSeries.mk (fun m => P m a b) : PowerSeries ℚ))
      * ((1 : Matrix (Fin N) (Fin N) (PowerSeries ℚ))
        - (PowerSeries.X : PowerSeries ℚ) •
            Matrix.of (fun i j : Fin N => PowerSeries.C (A i j : ℚ))) = 1 := by
    ext a b m
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [map_sub, map_sum, coeff_mk]
    cases m with
    | zero =>
      rw [P_zero, Matrix.one_apply]
      have h0 : ∀ l : Fin N, coeff 0 ((PowerSeries.mk (fun m => P m a l) : PowerSeries ℚ)
          * (X * C (A l b : ℚ))) = 0 := by
        intro l; rw [mul_left_comm, coeff_zero_X_mul]
      simp only [h0]
      split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff]
    | succ m =>
      have h0 : ∀ l : Fin N, coeff (m + 1) ((PowerSeries.mk (fun m => P m a l) : PowerSeries ℚ)
          * (X * C (A l b : ℚ))) = P m a l * (A l b : ℚ) := by
        intro l; rw [mul_left_comm, coeff_succ_X_mul, coeff_mul_C, coeff_mk]
      simp only [h0]
      rw [Fin.sum_univ_eq_sum_range (fun l => P m a l * (A l b : ℚ)) N,
        ← P_succ_ext m a b N a.2, sub_self, Matrix.one_apply]
      split_ifs <;> simp [coeff_one]
  rw [Matrix.inv_eq_left_inv key]
  rfl

/-- The row polynomial as a power series. -/
noncomputable def Rp (n : ℕ) : PowerSeries ℚ := PowerSeries.mk fun k => (T n k : ℚ)

/-- Entry (n,0) of the inverse of I - xA. -/
noncomputable def V (n : ℕ) : PowerSeries ℚ := PowerSeries.mk fun m => P m n 0

lemma R_coe (n : ℕ) : ((R n : Polynomial ℚ) : PowerSeries ℚ) = Rp n := by
  ext k
  rw [Polynomial.coeff_coe, R, Polynomial.finsetSum_coeff, Rp, coeff_mk]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [T_zero_of_lt n k (by rw [Finset.mem_range] at h; omega)]; simp

lemma Rp_rec (n : ℕ) :
    Rp (n + 1) = (1 + 2 * (n : PowerSeries ℚ) * X) * Rp n
      + 2 * X * (1 - X) * PowerSeries.derivative ℚ (Rp n) := by
  have e : (1 + 2 * (n : PowerSeries ℚ) * X) * Rp n
      + 2 * X * (1 - X) * PowerSeries.derivative ℚ (Rp n)
      = Rp n + X * (C (2 * (n : ℚ)) * Rp n + C (2 : ℚ) * PowerSeries.derivative ℚ (Rp n)
          - X * (C (2 : ℚ) * PowerSeries.derivative ℚ (Rp n))) := by
    rw [map_mul, map_natCast, map_ofNat]; ring
  rw [e]
  ext k
  rcases k with _ | _ | k
  · rw [map_add, coeff_zero_X_mul, Rp, Rp, coeff_mk, coeff_mk, T]; simp
  · rw [map_add, coeff_succ_X_mul, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_derivative,
      coeff_zero_X_mul, Rp, Rp]
    simp only [coeff_mk]
    rw [T]
    push_cast; ring
  · rw [map_add, coeff_succ_X_mul, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_derivative,
      coeff_succ_X_mul, coeff_C_mul, coeff_derivative,
      Rp, Rp]
    simp only [coeff_mk]
    rw [T]
    push_cast; ring

lemma V_rec (n : ℕ) (hn : 1 ≤ n) :
    (1 - X) * V (n + 1) = 2 * X * (1 - X) * PowerSeries.derivative ℚ (V n) - V n := by
  have e : 2 * X * (1 - X) * PowerSeries.derivative ℚ (V n) - V n
      = X * (C (2 : ℚ) * PowerSeries.derivative ℚ (V n)
          - X * (C (2 : ℚ) * PowerSeries.derivative ℚ (V n))) - V n := by
    rw [map_ofNat]; ring
  rw [e, sub_mul, one_mul]
  ext k
  rcases k with _ | _ | k
  · rw [map_sub, map_sub, coeff_zero_X_mul, coeff_zero_X_mul, V, V, coeff_mk, coeff_mk,
      P_zero, P_zero, if_neg (by omega), if_neg (by omega)]
  · rw [map_sub, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_sub, coeff_C_mul,
      coeff_derivative, coeff_zero_X_mul, V, V, coeff_mk, coeff_mk, coeff_mk]
    have h := P_col 0 n
    rw [h]; push_cast; ring
  · rw [map_sub, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_sub, coeff_C_mul,
      coeff_derivative, coeff_succ_X_mul, coeff_C_mul, coeff_derivative,
      V, V, coeff_mk, coeff_mk, coeff_mk, coeff_mk]
    have h := P_col (k + 1) n
    rw [h]; push_cast; ring

lemma key_base : X * Rp 1 = (1 - X) ^ (0 + 2) * V 1 := by
  have e : (1 - X) ^ (0 + 2) * V 1 = V 1 - X * (C (2 : ℚ) * V 1 - X * V 1) := by
    rw [map_ofNat]; ring
  rw [e]
  ext k
  rcases k with _ | _ | k
  · rw [map_sub, coeff_zero_X_mul, coeff_zero_X_mul, V, coeff_mk, P_row1]; simp
  · rw [map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_zero_X_mul,
      V, coeff_mk, coeff_mk, P_row1, P_row1, Rp, coeff_mk, T, T]
    push_cast; ring
  · rw [map_sub, coeff_succ_X_mul, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_succ_X_mul,
      V, coeff_mk, coeff_mk, coeff_mk, P_row1, P_row1, P_row1, Rp, coeff_mk, T_one_succ]
    push_cast; ring

lemma key (n : ℕ) : X * Rp (n + 1) = (1 - X) ^ (n + 2) * V (n + 1) := by
  induction n with
  | zero => exact key_base
  | succ n ih =>
    have hR := Rp_rec (n + 1)
    have hV := V_rec (n + 1) (by omega)
    have hD := congrArg (PowerSeries.derivative ℚ) ih
    rw [Derivation.leibniz, Derivation.leibniz, derivative_X, derivative_pow, map_sub,
      derivative_one, derivative_X] at hD
    simp only [smul_eq_mul] at hD
    push_cast at hD hR
    linear_combination X * hR - (1 - X) ^ (n + 2) * hV + 2 * X * (1 - X) * hD
      + (2 * ((n : PowerSeries ℚ) + 2) * X - 1) * ih

end OMA.P185410

theorem OMA.solution : type_of% @OMA.S_oeis_a185410.main := by
  intro N n hn hlt
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [OMA.P185410.inv_entry, OMA.P185410.R_coe]
  have h := OMA.P185410.key n
  have hu : ((1 : PowerSeries ℚ) - PowerSeries.X) ^ (n + 1 + 1)
      * (((1 : PowerSeries ℚ) - PowerSeries.X) ^ (n + 1 + 1))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  rw [h, mul_right_comm, hu, one_mul]
  rfl
