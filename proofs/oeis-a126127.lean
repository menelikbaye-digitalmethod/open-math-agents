import OMAStatements.S_oeis_a126127

-- Problem: A126127: Inverse square of A061554.
-- Credit: @ceejcake

/-! M is the Riordan array (1/(1-x-x^2 c(x^2)), x c(x^2)); its inverse Mi is the Riordan array
((1-x)/(1+x^2), x/(1+x^2)), given by Mi(n,k) = Mi(n-1,k-1) - Mi(n-2,k) with the first two rows
1 and -1, 1. We check Mi * M = 1 by induction on the row, from M(n+1,k) = M(n,k-1) + M(n,k+1)
(and M(n+1,0) = M(n,0) + M(n,1)). For an array B, row n+2 of Mi * B is row n+1 of Mi times B
shifted up by one row, minus row n of Mi * B. Applied to P = Mi * Mi and to Z = Mi * (Mi shifted
down by one row), this gives three linear recurrences in the row index whose combination is
(1-xy+3x^2-x^3y+x^4) P = (1-x)(1-x+x^2) for the bivariate g.f. P; so P is the coefficient array of
the conjectured g.f., and P = M^(-2) on every leading block. -/

namespace A126127Aux

open OMA.S_oeis_a126127 MvPowerSeries

/-- The inverse of A061554 (a signed A046854). -/
def Mi : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 1 then 1 else if k = 0 then -1 else 0
  | n + 2, 0 => - Mi n 0
  | n + 2, k + 1 => Mi (n + 1) k - Mi n (k + 1)

theorem Mi_s0 (n : ℕ) : Mi (n + 2) 0 = - Mi n 0 := by rw [Mi]

theorem Mi_ss (n k : ℕ) : Mi (n + 2) (k + 1) = Mi (n + 1) k - Mi n (k + 1) := by rw [Mi]

theorem Mi_eq_zero : ∀ n k, n < k → Mi n k = 0
  | 0, k, h => by rw [Mi, if_neg (by omega)]
  | 1, k, h => by rw [Mi, if_neg (by omega), if_neg (by omega)]
  | n + 2, 0, h => absurd h (by omega)
  | n + 2, k + 1, h => by
    rw [Mi_ss, Mi_eq_zero (n + 1) k (by omega), Mi_eq_zero n (k + 1) (by omega), sub_zero]

/-- Row n of Mi times the array B. -/
def mul (B : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ := ∑ j ∈ Finset.range (n + 1), Mi n j * B j k

theorem mul_ext (B : ℕ → ℕ → ℚ) (n k N : ℕ) (h : n + 1 ≤ N) :
    ∑ j ∈ Finset.range N, Mi n j * B j k = mul B n k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro j hj hj'
  rw [Finset.mem_range] at hj hj'
  rw [Mi_eq_zero n j (by omega), zero_mul]

theorem mul_zero' (B : ℕ → ℕ → ℚ) (k : ℕ) : mul B 0 k = B 0 k := by
  simp [mul, Mi]

theorem mul_one' (B : ℕ → ℕ → ℚ) (k : ℕ) : mul B 1 k = B 1 k - B 0 k := by
  simp [mul, Finset.sum_range_succ, Mi]
  ring

theorem mul_two (B : ℕ → ℕ → ℚ) (n k : ℕ) :
    mul B (n + 2) k = mul (fun j k => B (j + 1) k) (n + 1) k - mul B n k := by
  rw [← mul_ext B n k (n + 2 + 1) (by omega)]
  unfold mul
  rw [Finset.sum_range_succ' (fun j => Mi (n + 2) j * B j k),
    Finset.sum_range_succ' (fun j => Mi n j * B j k)]
  simp only [Mi_ss, Mi_s0, sub_mul, Finset.sum_sub_distrib]
  ring

theorem M_s0 (n : ℕ) : M (n + 1) 0 = M n 0 + M n 1 := by
  unfold M
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · simp
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show (2 * (m + 1) + 1 - 0) / 2 = m + 1 by omega,
        show (2 * (m + 1) - 0) / 2 = m + 1 by omega,
        show (2 * (m + 1) - 1) / 2 = m by omega, Nat.choose_succ_succ' (2 * (m + 1)) m]
      push_cast
      ring
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show (2 * m + 1 + 1 - 0) / 2 = m + 1 by omega,
      show (2 * m + 1 - 0) / 2 = m by omega,
      show (2 * m + 1 - 1) / 2 = m by omega, Nat.choose_succ_succ' (2 * m + 1) m,
      Nat.choose_symm_half]
    push_cast
    ring

theorem M_ss (n k : ℕ) : M (n + 1) (k + 1) = M n k + M n (k + 2) := by
  unfold M
  by_cases h : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases d with _ | _ | d
    · simp
    · simp
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show k + (d + 2) + 1 - (k + 1) = d + 2 by omega,
        show k + (d + 2) - k = d + 2 by omega,
        show k + (d + 2) - (k + 2) = d by omega,
        show (d + 2) / 2 = d / 2 + 1 by omega, Nat.choose_succ_succ']
      push_cast
      ring
  · rw [if_neg (by omega), if_neg h, if_neg (by omega)]
    simp

theorem MiM : ∀ n k, mul M n k = if n = k then 1 else 0
  | 0, k => by
    rw [mul_zero']
    rcases k with _ | k <;> simp [M]
  | 1, k => by
    rw [mul_one']
    rcases k with _ | _ | k <;> simp [M]
  | n + 2, 0 => by
    have h : mul (fun j k => M (j + 1) k) (n + 1) 0 = mul M (n + 1) 0 + mul M (n + 1) 1 := by
      unfold mul
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only
      rw [M_s0, mul_add]
    rw [mul_two, h, MiM (n + 1) 0, MiM (n + 1) 1, MiM n 0]
    split_ifs <;> first | omega | norm_num
  | n + 2, k + 1 => by
    have h : mul (fun j k => M (j + 1) k) (n + 1) (k + 1) =
        mul M (n + 1) k + mul M (n + 1) (k + 2) := by
      unfold mul
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only
      rw [M_ss, mul_add]
    rw [mul_two, h, MiM (n + 1) k, MiM (n + 1) (k + 2), MiM n (k + 1)]
    split_ifs <;> first | omega | norm_num

/-- Mi shifted down by one row. -/
def Dm : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j + 1, k => Mi j k

/-- P = Mi * Mi. -/
def P (n k : ℕ) : ℚ := mul Mi n k

/-- Z = Mi * Dm. -/
def Z (n k : ℕ) : ℚ := mul Dm n k

theorem Mi_succ_zero (j : ℕ) : Mi (j + 1) 0 = - Dm j 0 - if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · simp [Mi, Dm]
  · rw [Mi_s0]
    simp [Dm]

theorem Mi_succ_succ (j k : ℕ) : Mi (j + 1) (k + 1) = Mi j k - Dm j (k + 1) := by
  rcases j with _ | j
  · simp [Mi, Dm]
  · rw [Mi_ss]
    rfl

theorem PS0 (n : ℕ) : P (n + 2) 0 = - Z (n + 1) 0 - Mi (n + 1) 0 - P n 0 := by
  unfold P Z
  rw [mul_two]
  have : mul (fun j k => Mi (j + 1) k) (n + 1) 0 = - mul Dm (n + 1) 0 - Mi (n + 1) 0 := by
    unfold mul
    simp only [Mi_succ_zero, mul_sub, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_range]
    simp
  linear_combination this

theorem PSS (n k : ℕ) : P (n + 2) (k + 1) = P (n + 1) k - Z (n + 1) (k + 1) - P n (k + 1) := by
  unfold P Z
  rw [mul_two]
  have : mul (fun j k => Mi (j + 1) k) (n + 1) (k + 1) = mul Mi (n + 1) k - mul Dm (n + 1) (k + 1) := by
    unfold mul
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only
    rw [Mi_succ_succ, mul_sub]
  rw [this]

theorem ZS (n k : ℕ) : Z (n + 2) k = P (n + 1) k - Z n k := by
  unfold P Z
  rw [mul_two]
  rfl

theorem P0 (k : ℕ) : P 0 k = Mi 0 k := mul_zero' _ _
theorem P1 (k : ℕ) : P 1 k = Mi 1 k - Mi 0 k := mul_one' _ _
theorem Z0 (k : ℕ) : Z 0 k = 0 := mul_zero' _ _
theorem Z1 (k : ℕ) : Z 1 k = Mi 0 k := by
  rw [Z, mul_one']
  simp [Dm]

/-- The coefficient array P as a power series in x = X 0 and y = X 1. -/
def F : MvPowerSeries (Fin 2) ℚ := fun e => P (e 0) (e 1)

theorem hm (a b : ℕ) (c : ℚ) :
    (monomial (Finsupp.single 0 a + Finsupp.single 1 b) c : MvPowerSeries (Fin 2) ℚ) =
      C c * X 0 ^ a * X 1 ^ b := by
  rw [X_pow_eq, X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial]
  simp

theorem le_iff2 (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 a + Finsupp.single 1 b ≤ e ↔ a ≤ e 0 ∧ b ≤ e 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]
  simp

theorem cm (a b : ℕ) (c : ℚ) (e : Fin 2 →₀ ℕ) :
    coeff e (C c * X 0 ^ a * X 1 ^ b * F) =
      if a ≤ e 0 ∧ b ≤ e 1 then c * P (e 0 - a) (e 1 - b) else 0 := by
  rw [← hm, coeff_monomial_mul]
  by_cases h : a ≤ e 0 ∧ b ≤ e 1
  · rw [if_pos ((le_iff2 a b e).mpr h), if_pos h, coeff_apply]
    simp [F]
  · rw [if_neg (mt (le_iff2 a b e).mp h), if_neg h]

theorem cmono (a b : ℕ) (c : ℚ) (e : Fin 2 →₀ ℕ) :
    coeff e (C c * X 0 ^ a * X 1 ^ b : MvPowerSeries (Fin 2) ℚ) =
      if e 0 = a ∧ e 1 = b then c else 0 := by
  rw [← hm, coeff_monomial]
  congr 1
  rw [Finsupp.ext_iff, Fin.forall_fin_two]
  simp

theorem rec (n k : ℕ) :
    ((if 0 ≤ n ∧ 0 ≤ k then 1 * P (n - 0) (k - 0) else 0) -
        (if 1 ≤ n ∧ 1 ≤ k then 1 * P (n - 1) (k - 1) else 0) +
        (if 2 ≤ n ∧ 0 ≤ k then 3 * P (n - 2) (k - 0) else 0) -
        (if 3 ≤ n ∧ 1 ≤ k then 1 * P (n - 3) (k - 1) else 0) +
        (if 4 ≤ n ∧ 0 ≤ k then 1 * P (n - 4) (k - 0) else 0)) =
      (if n = 0 ∧ k = 0 then 1 else 0) - (if n = 1 ∧ k = 0 then 2 else 0) +
        (if n = 2 ∧ k = 0 then 2 else 0) - (if n = 3 ∧ k = 0 then 1 else 0) := by
  have d1 : ∀ k, P 1 (k + 1) - P 0 k = 0 := by
    intro k
    rw [P1, P0]
    rcases k with _ | k <;> simp [Mi]
  rcases n with _ | _ | _ | _ | n <;> rcases k with _ | k <;> simp
  · simp [P0, Mi]
  · simp [P0, Mi]
  · simp [P1, Mi]
    norm_num
  · exact d1 k
  · rw [PS0, Z1, P0]
    simp [Mi]
    norm_num
  · rw [PSS 0 k, Z1, P0]
    simp [Mi]
  · have h1 : P 3 0 = -Z 2 0 - Mi 2 0 - P 1 0 := PS0 1
    have h2 : Z 2 0 = P 1 0 - Z 0 0 := ZS 0 0
    rw [h1, h2, Z0, Mi_s0, P1]
    simp [Mi]
    norm_num
  · have h1 : P 3 (k + 1) = P 2 k - Z 2 (k + 1) - P 1 (k + 1) := PSS 1 k
    have h2 : Z 2 (k + 1) = P 1 (k + 1) - Z 0 (k + 1) := ZS 0 (k + 1)
    rw [h1, h2, Z0]
    linear_combination d1 k
  · have h1 : P (n + 4) 0 = -Z (n + 3) 0 - Mi (n + 3) 0 - P (n + 2) 0 := PS0 (n + 2)
    have h2 : Z (n + 3) 0 = P (n + 2) 0 - Z (n + 1) 0 := ZS (n + 1) 0
    have h3 := PS0 n
    have h4 : Mi (n + 3) 0 = - Mi (n + 1) 0 := Mi_s0 (n + 1)
    simp only [show n + 1 + 1 + 1 + 1 = n + 4 from rfl]
    linear_combination h1 - h2 + h3 - h4
  · have h1 : P (n + 4) (k + 1) = P (n + 3) k - Z (n + 3) (k + 1) - P (n + 2) (k + 1) :=
      PSS (n + 2) k
    have h2 : Z (n + 3) (k + 1) = P (n + 2) (k + 1) - Z (n + 1) (k + 1) := ZS (n + 1) (k + 1)
    have h3 := PSS n k
    simp only [show n + 1 + 1 + 1 + 1 = n + 4 from rfl, show n + 1 + 1 + 1 = n + 3 from rfl]
    linear_combination h1 - h2 + h3

theorem key : (1 - X 0 * X 1 + 3 * X 0 ^ 2 - X 0 ^ 3 * X 1 + X 0 ^ 4 : MvPowerSeries (Fin 2) ℚ) * F =
    (1 - X 0) * (1 - X 0 + X 0 ^ 2) := by
  have e1 : (1 - X 0 * X 1 + 3 * X 0 ^ 2 - X 0 ^ 3 * X 1 + X 0 ^ 4 : MvPowerSeries (Fin 2) ℚ) * F =
      C 1 * X 0 ^ 0 * X 1 ^ 0 * F - C 1 * X 0 ^ 1 * X 1 ^ 1 * F + C 3 * X 0 ^ 2 * X 1 ^ 0 * F
        - C 1 * X 0 ^ 3 * X 1 ^ 1 * F + C 1 * X 0 ^ 4 * X 1 ^ 0 * F := by
    simp only [map_one, pow_zero, pow_one, mul_one, one_mul, map_ofNat]
    ring
  have e2 : ((1 - X 0) * (1 - X 0 + X 0 ^ 2) : MvPowerSeries (Fin 2) ℚ) =
      C 1 * X 0 ^ 0 * X 1 ^ 0 - C 2 * X 0 ^ 1 * X 1 ^ 0 + C 2 * X 0 ^ 2 * X 1 ^ 0
        - C 1 * X 0 ^ 3 * X 1 ^ 0 := by
    simp only [map_one, pow_zero, pow_one, mul_one, one_mul, map_ofNat]
    ring
  rw [e1, e2]
  ext e
  simp only [map_add, map_sub, cm, cmono]
  exact rec (e 0) (e 1)

/-- The leading N x N block of Mi. -/
def Q (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j => Mi i j

end A126127Aux

open OMA.S_oeis_a126127 A126127Aux MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126127.main := by
  intro N n k hn hk
  have hQB : Q N * block N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, block, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun l => Mi i l * M l j) N, mul_ext M i j N (by omega), MiM]
    simp [Fin.ext_iff]
  have hinv : (block N ^ 2)⁻¹ = Q N *
      Q N := by
    apply Matrix.inv_eq_left_inv
    rw [sq, Matrix.mul_assoc, ← Matrix.mul_assoc _ (block N) (block N), hQB, Matrix.one_mul, hQB]
  have hD : constantCoeff (1 - X 0 * X 1 + 3 * X 0 ^ 2 - X 0 ^ 3 * X 1 + X 0 ^ 4 :
      MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
    simp
  have hG : G = F := by
    unfold G
    rw [← key, mul_comm _ F, mul_assoc, MvPowerSeries.mul_inv_cancel _ hD, mul_one]
  rw [hinv, hG, Matrix.mul_apply, coeff_apply]
  have hF : F (Finsupp.single 0 n + Finsupp.single 1 k) = P n k := by simp [F]
  rw [hF]
  simp only [Q, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => Mi n l * Mi l k) N, mul_ext Mi n k N (by omega)]
  rfl
