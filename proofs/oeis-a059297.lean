import OMAStatements.S_oeis_a059297

/-!
# Mathar's inverse for the triangle of idempotent numbers

This proof of the identity first formalized by @prasledi computes the reverse matrix product.
Multiplying a row of Abel polynomial coefficients by column k of A059297 extracts the
degree-k coefficient after translating the polynomial by k. Two adjacent binomial terms
cancel off the diagonal.
-/

namespace OMA.S_oeis_a059297.Proof
open OMA.S_oeis_a059297 Polynomial Finset

private noncomputable def abel : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X * (X - C ((n + 1 : ℕ) : ℤ)) ^ n

private lemma entry (n j : ℕ) : A137452 n j = (abel n).coeff j := by
  cases n <;> simp [abel, A137452, coeff_one, eq_comm]

private lemma row_degree (n : ℕ) : (abel n).natDegree ≤ n := by
  cases n with
  | zero => simp [abel]
  | succ n =>
    apply natDegree_mul_le.trans
    simp only [natDegree_X, natDegree_pow, natDegree_X_sub_C, mul_one]
    omega

private lemma translate (p : ℤ[X]) (N k : ℕ) (hp : p.natDegree < N) :
    (∑ j ∈ range N, p.coeff j * ((j.choose k : ℤ) * (k : ℤ) ^ (j - k))) =
      (taylor (k : ℤ) p).coeff k := by
  conv_rhs => rw [as_sum_range' p N hp]
  simp only [map_sum, finsetSum_coeff, taylor_monomial, coeff_C_mul, coeff_X_add_C_pow]
  exact sum_congr rfl fun j _ => by ac_rfl

private lemma cancel (n k : ℕ) :
    ((X + C (k : ℤ)) * (X + C ((k : ℤ) - ((n + 1 : ℕ) : ℤ))) ^ n : ℤ[X]).coeff k =
      if n + 1 = k then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, coeff_X_add_C_pow]
    rcases lt_trichotomy k n with h | rfl | h
    · have hc : (n.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) = (n.choose k : ℤ) * ((n - k : ℕ) : ℤ) := by
        exact_mod_cast Nat.choose_succ_right_eq n k
      have hz : ((k + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) + ((n - k : ℕ) : ℤ) = 0 := by omega
      split_ifs with he
      · omega
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
      linear_combination (((k + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ (n - (k + 1)) * (hc + (n.choose k : ℤ) * hz)
    · simp
    · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n<k + 1 by omega), h.ne]


private lemma shifted (n k : ℕ) :
    (taylor (k : ℤ) (abel n)).coeff k = if n = k then 1 else 0 := by
  cases n with
  | zero =>
    simp only [abel, taylor_one, coeff_C]
    exact if_congr eq_comm rfl rfl
  | succ n =>
    simpa only [abel, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_assoc]
      using cancel n k

private lemma reverse_mul (N : ℕ) : block A137452 N * block A059297 N = 1 := by
  ext i k
  simp only [block, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => A137452 i j * A059297 j k) N]
  simp only [entry, A059297]
  rw [translate _ _ _ ((row_degree i).trans_lt i.isLt), shifted]
  exact if_congr Fin.val_inj rfl rfl

end OMA.S_oeis_a059297.Proof

open OMA.S_oeis_a059297.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a059297.main := fun N =>
  ⟨mul_eq_one_comm.mp (reverse_mul N), reverse_mul N⟩
