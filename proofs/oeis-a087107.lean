import OMAStatements.S_oeis_a087107
import Mathlib

-- Problem: A087107: Coefficients of combinatorial formulas for the sums of p-th powers of tetrahedral numbers.
-- Upstream: formal-conjectures statements/oeis-a087107.lean:0 (declaration OMA.S_oeis_a087107.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Bala's T(q, k) is the k-th forward difference at 0 of x ↦ C(x+3,3)^q, a polynomial of degree 3q,
so it vanishes for k > 3q and the Gregory-Newton formula gives C(x+3,3)^q = Σ_k T(q,k) C(x,k).
Since 4*C(n+3,4)*C(n-1,k)/(k+4) = C(k+3,3)*C(n+3,k+4) and C(k+3,3)*C(m+4,k+3) = C(m+4,3)*C(m+1,k),
summing gives the defining identity for Bala's row. Uniqueness: the functions n ↦ C(n+3,k+4)
are triangular (C(k+4, j+4) = 0 for j > k), so the coefficients are determined. -/

namespace OMA.P_oeis_a087107

open OMA.S_oeis_a087107 Finset Polynomial

private lemma sum_Icc_one (f : ℕ → ℚ) (k : ℕ) :
    ∑ m ∈ Icc 1 (k + 1), f m = ∑ m ∈ range (k + 1), f (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (k + 1)]

private lemma choose3 (x : ℕ) :
    (((x + 3).choose 3 : ℕ) : ℚ) = ((x : ℚ) + 3) * ((x : ℚ) + 2) * ((x : ℚ) + 1) / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x + 3) 3
  have h2 : (x + 3).descFactorial 3 = (x + 3 - 2) * ((x + 3 - 1) * ((x + 3 - 0) * 1)) := rfl
  rw [h2, show x + 3 - 2 = x + 1 by omega, show x + 3 - 1 = x + 2 by omega, Nat.sub_zero,
    mul_one] at h
  have h6 : Nat.factorial 3 = 6 := rfl
  rw [h6] at h
  have hq : ((x + 1 : ℕ) : ℚ) * (((x + 2 : ℕ) : ℚ) * ((x + 3 : ℕ) : ℚ)) =
      6 * (((x + 3).choose 3 : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  linear_combination (-1 / 6 : ℚ) * hq

/-- The cubic polynomial (X+3)(X+2)(X+1)/6, whose value at x is C(x+3, 3). -/
private noncomputable def P3 : ℚ[X] := C (1 / 6 : ℚ) * ((X + C 3) * (X + C 2) * (X + C 1))

private lemma P3_eval (x : ℕ) : P3.eval (x : ℚ) = (((x + 3).choose 3 : ℕ) : ℚ) := by
  rw [choose3, P3]
  simp only [eval_mul, eval_C, eval_add, eval_X]
  ring

private lemma P3_deg : P3.natDegree ≤ 3 := by
  unfold P3
  have e1 := natDegree_X_add_C (3 : ℚ)
  have e2 := natDegree_X_add_C (2 : ℚ)
  have e3 := natDegree_X_add_C (1 : ℚ)
  have m1 := natDegree_mul_le (p := X + C (3 : ℚ)) (q := X + C 2)
  have m2 := natDegree_mul_le (p := (X + C (3 : ℚ)) * (X + C 2)) (q := X + C 1)
  have h0 := natDegree_C_mul_le (1 / 6 : ℚ) ((X + C (3 : ℚ)) * (X + C 2) * (X + C 1))
  omega

private lemma T_eq (q k : ℕ) : (fwdDiff (1 : ℚ))^[k] (P3 ^ q).eval 0 = (bala q k : ℚ) := by
  rw [fwdDiff_iter_eq_sum_shift (1 : ℚ) (P3 ^ q).eval k 0, bala]
  simp only [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one, eval_pow, P3_eval, Int.cast_sum,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hpow : (-1 : ℚ) ^ (k + j) = (-1) ^ (k - j) := by
    rw [show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul]
    norm_num
  linear_combination (-((k.choose j : ℕ) : ℚ) * (((j + 3).choose 3 : ℕ) : ℚ) ^ q) * hpow

private lemma T_zero (q k : ℕ) (hk : 3 * q < k) : (bala q k : ℚ) = 0 := by
  have hd : (P3 ^ q).natDegree < k :=
    lt_of_le_of_lt (natDegree_pow_le_of_le q P3_deg) (by omega)
  have h0 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd
  rw [← T_eq, h0, Pi.zero_apply]

private lemma newton (q x : ℕ) :
    (((x + 3).choose 3 : ℕ) : ℚ) ^ q =
      ∑ k ∈ range (3 * q + 1), ((x.choose k : ℕ) : ℚ) * (bala q k : ℚ) := by
  have h : (P3 ^ q).eval (0 + x • (1 : ℚ)) =
      ∑ k ∈ range (x + 1), x.choose k • (fwdDiff (1 : ℚ))^[k] (P3 ^ q).eval 0 :=
    shift_eq_sum_fwdDiff_iter (1 : ℚ) (P3 ^ q).eval x 0
  rw [zero_add, nsmul_eq_mul, mul_one, eval_pow, P3_eval] at h
  have hC : ∀ k ∈ range (x + 1), x.choose k • (fwdDiff (1 : ℚ))^[k] (P3 ^ q).eval 0 =
      ((x.choose k : ℕ) : ℚ) * (bala q k : ℚ) := fun k _ => by rw [T_eq, nsmul_eq_mul]
  have hA : ∑ k ∈ range (x + 1), ((x.choose k : ℕ) : ℚ) * (bala q k : ℚ) =
      ∑ k ∈ range (x + 3 * q + 2), ((x.choose k : ℕ) : ℚ) * (bala q k : ℚ) := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hB : ∑ k ∈ range (3 * q + 1), ((x.choose k : ℕ) : ℚ) * (bala q k : ℚ) =
      ∑ k ∈ range (x + 3 * q + 2), ((x.choose k : ℕ) : ℚ) * (bala q k : ℚ) := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [T_zero q k (by omega)]
      simp
  rw [h, Finset.sum_congr rfl hC, hA, hB]

private lemma L2 (k m : ℕ) :
    (k + 3).choose 3 * (m + 4).choose (k + 3) = (m + 4).choose 3 * (m + 1).choose k := by
  have h := Nat.choose_mul (n := m + 4) (k := k + 3) (s := 3) (by omega)
  rw [show m + 4 - 3 = m + 1 by omega, show k + 3 - 3 = k by omega] at h
  rw [mul_comm]
  exact h

private lemma L3 (m k : ℕ) :
    4 * (((m + 4).choose 4 : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) =
      ((k : ℚ) + 4) * (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 4) : ℕ) : ℚ) := by
  have e1 : (m + 4) * (m + 3).choose 3 = (m + 4).choose 4 * 4 := Nat.add_one_mul_choose_eq (m + 3) 3
  have e2 : (m + 4) * (m + 3).choose (k + 3) = (m + 4).choose (k + 4) * (k + 4) :=
    Nat.add_one_mul_choose_eq (m + 3) (k + 3)
  have e3 : (m + 3).choose (k + 3) * (k + 3).choose 3 = (m + 3).choose 3 * m.choose k := by
    have := Nat.choose_mul (n := m + 3) (k := k + 3) (s := 3) (by omega)
    rwa [show m + 3 - 3 = m by omega, show k + 3 - 3 = k by omega] at this
  have f1 : ((m : ℚ) + 4) * (((m + 3).choose 3 : ℕ) : ℚ) = (((m + 4).choose 4 : ℕ) : ℚ) * 4 := by
    exact_mod_cast e1
  have f2 : ((m : ℚ) + 4) * (((m + 3).choose (k + 3) : ℕ) : ℚ) =
      (((m + 4).choose (k + 4) : ℕ) : ℚ) * ((k : ℚ) + 4) := by
    exact_mod_cast e2
  have f3 : (((m + 3).choose (k + 3) : ℕ) : ℚ) * (((k + 3).choose 3 : ℕ) : ℚ) =
      (((m + 3).choose 3 : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) := by
    exact_mod_cast e3
  linear_combination (-((m.choose k : ℕ) : ℚ)) * f1 + (((k + 3).choose 3 : ℕ) : ℚ) * f2 -
    ((m : ℚ) + 4) * f3

private lemma E (q m : ℕ) :
    ∑ i ∈ Icc 1 (m + 1), (((i + 2).choose 3 : ℕ) : ℚ) ^ (q + 1) =
      ∑ k ∈ range (3 * q + 1),
        (bala q k : ℚ) * (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 4) : ℕ) : ℚ) := by
  induction m with
  | zero =>
    have hz : ∑ k ∈ range (3 * q), (bala q (k + 1) : ℚ) * (((k + 1 + 3).choose 3 : ℕ) : ℚ) *
        (((0 + 4).choose (k + 1 + 4) : ℕ) : ℚ) = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [Nat.choose_eq_zero_of_lt (show 0 + 4 < k + 1 + 4 by omega)]; simp)
    rw [Finset.sum_range_succ', hz]
    simp [bala]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hp : ∀ k ∈ range (3 * q + 1),
        (bala q k : ℚ) * (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 1 + 4).choose (k + 4) : ℕ) : ℚ) =
          (bala q k : ℚ) * (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 4) : ℕ) : ℚ) +
            (((m + 4).choose 3 : ℕ) : ℚ) * ((((m + 1).choose k : ℕ) : ℚ) * (bala q k : ℚ)) := by
      intro k _
      have e : (m + 1 + 4).choose (k + 4) = (m + 4).choose (k + 3) + (m + 4).choose (k + 4) :=
        Nat.choose_succ_succ' (m + 4) (k + 3)
      have l2' : (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 3) : ℕ) : ℚ) =
          (((m + 4).choose 3 : ℕ) : ℚ) * (((m + 1).choose k : ℕ) : ℚ) := by
        exact_mod_cast L2 k m
      rw [e]
      push_cast
      linear_combination (bala q k : ℚ) * l2'
    rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, ← Finset.mul_sum, ← newton q (m + 1),
      show m + 1 + 1 + 2 = m + 4 by omega, show m + 1 + 3 = m + 4 by omega]
    ring

private lemma U (q : ℕ) (d : ℕ → ℚ)
    (h : ∀ m, ∑ k ∈ range (3 * q + 1),
      d k * (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 4) : ℕ) : ℚ) = 0) :
    ∀ k, k < 3 * q + 1 → d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 := h k
    rw [Finset.sum_eq_single k] at h1
    · rw [Nat.choose_self, Nat.cast_one, mul_one] at h1
      have hpos : (((k + 3).choose 3 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : 3 ≤ k + 3)).ne'
      exact (mul_eq_zero.mp h1).resolve_right hpos
    · intro b hb hbk
      rcases Nat.lt_or_gt_of_ne hbk with hlt | hgt
      · rw [ih b hlt (by omega)]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : k + 4 < b + 4)]
        simp
    · intro hk'
      exact absurd (Finset.mem_range.mpr hk) hk'

end OMA.P_oeis_a087107

open OMA.P_oeis_a087107 OMA.S_oeis_a087107 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a087107.main := by
  intro c p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hrow : 3 * (q + 1) - 2 = 3 * q + 1 := by omega
  have key : ∀ m : ℕ, 4 * (((m + 1 + 3).choose 4 : ℕ) : ℚ) *
      ∑ i ∈ Icc 1 (3 * q + 1), c i (q + 1) * (((m + 1 - 1).choose (i - 1) : ℕ) : ℚ) / ((i : ℚ) + 3) =
      ∑ k ∈ range (3 * q + 1),
        c (k + 1) (q + 1) * (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 4) : ℕ) : ℚ) := by
    intro m
    rw [sum_Icc_one, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have l3 := L3 m k
    rw [show m + 1 + 3 = m + 4 by omega, show m + 1 - 1 = m by omega, show k + 1 - 1 = k by omega]
    push_cast
    have hk : (k : ℚ) + 1 + 3 ≠ 0 := by positivity
    field_simp
    linear_combination (c (k + 1) (q + 1)) * l3
  constructor
  · intro hR i hi
    have hi' := Finset.mem_Icc.mp hi
    have hd : ∀ m, ∑ k ∈ range (3 * q + 1), (c (k + 1) (q + 1) - (bala q k : ℚ)) *
        (((k + 3).choose 3 : ℕ) : ℚ) * (((m + 4).choose (k + 4) : ℕ) : ℚ) = 0 := by
      intro m
      have h1 := hR (m + 1) (by omega)
      rw [hrow, key m, E q m] at h1
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have h2 := U q _ hd (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h2
    rw [show q + 1 - 1 = q by omega]
    linarith
  · intro hc
    show ∀ n : ℕ, 1 ≤ n → _
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hrow, key m, E q m]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [hc (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), show q + 1 - 1 = q by omega,
      show k + 1 - 1 = k by omega]
