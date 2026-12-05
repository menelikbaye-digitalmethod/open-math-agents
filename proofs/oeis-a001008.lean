import OMAStatements.S_oeis_a001008

/-!
A finite-difference proof of P. Bala's harmonic-number identity (OEIS A001008).
Tong Niu gave a generating-function proof in arXiv:2604.23206.

The quotient of (binomial(n+aX,n) − 1) by X is a polynomial of degree
less than n. Subtract the corresponding polynomial for a = −1 and take
the nth forward difference. The binomial(n−k,n) terms vanish for 1 ≤ k ≤ n.
-/

namespace OMA.A001008

open Polynomial Finset

noncomputable def slope (a : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 =>
    let c := C (a / ((n : ℚ) + 1))
    slope a n * (1 + c * X) + c

noncomputable def divided (a : ℚ) (n : ℕ) : ℚ[X] := slope a n - slope (-1) n

theorem slope_degree (a : ℚ) (n : ℕ) : (slope a (n + 1)).natDegree ≤ n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope, natDegree_add_C]
    apply natDegree_mul_le.trans
    apply add_le_add ih
    compute_degree

theorem divided_degree (a : ℚ) (n : ℕ) : (divided a (n + 1)).natDegree ≤ n :=
  (natDegree_sub_le _ _).trans (max_le (slope_degree a n) (slope_degree (-1) n))

theorem slope_at_zero (a : ℚ) (n : ℕ) : (slope a n).eval 0 = a * S_oeis_a001008.H n := by
  induction n with
  | zero => simp [slope, S_oeis_a001008.H]
  | succ n ih =>
    simp [slope, ih, S_oeis_a001008.H, Finset.sum_range_succ, mul_add, div_eq_mul_inv]

theorem divided_at_zero (a : ℚ) (n : ℕ) :
    (divided a n).eval 0 = (a + 1) * S_oeis_a001008.H n := by
  simp [divided, slope_at_zero, add_mul]

/-- Multiplying the slope by x and adding 1 recovers the binomial coefficient.
The induction uses (n+1)·choose(y+1,n+1) = (y+1)·choose(y,n). -/
lemma choose_eval (a x : ℚ) (n : ℕ) :
    Ring.choose ((n : ℚ) + a * x) n = 1 + x * (slope a n).eval x := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    have h := Ring.choose_smul_choose (((n : ℚ) + a * x) + 1)
      (n := n + 1) (k := 1) (by omega)
    simp [nsmul_eq_mul, ih] at h
    rw [Nat.cast_succ, add_right_comm (n : ℚ) 1 (a * x)]
    simp only [slope, eval_add, eval_mul, eval_C, eval_one, eval_X]
    field_simp
    linear_combination h

lemma divided_at_node (m : ℤ) {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (n.choose k : ℚ) * (divided ((m : ℚ) - 1) n).eval (k : ℚ) * k =
      Ring.choose ((m * k : ℤ) : ℚ) k * Ring.choose ((n + (m - 1) * k : ℤ) : ℚ) (n - k) := by
  -- At each positive interpolation node the correction is choose(n-k,n) = 0.
  have root := choose_eval (-1) (k : ℚ) n
  rw [neg_one_mul, ← sub_eq_add_neg, ← Nat.cast_sub hkn, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega)] at root
  have h := Ring.choose_smul_choose ((n : ℚ) + ((m : ℚ) - 1) * k)
    (k := n - k) (n := n) (Nat.sub_le n k)
  rw [nsmul_eq_mul, Nat.choose_symm hkn, Nat.sub_sub_self hkn, Nat.cast_sub hkn,
    show (n : ℚ) + ((m : ℚ) - 1) * k - ((n : ℚ) - k) = m * (k : ℚ) by ring,
    choose_eval] at h
  push_cast
  rw [mul_comm (Ring.choose _ k), ← h]
  simp only [divided, eval_sub]
  linear_combination (n.choose k : ℚ) * root

lemma alternating_eval {n : ℕ} (P : Polynomial ℚ) (hP : P.natDegree < n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) * n.choose k * P.eval (k : ℚ) =
      P.eval 0 := by
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) (0 : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at hz
  -- Multiplying by (-1)^n matches the signs in the forward difference.
  have h : ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * n.choose k * P.eval (k : ℚ) = 0 := by
    apply (neg_one_pow_mul_eq_zero_iff (n := n)).mp
    rw [mul_sum]
    convert hz using 1 <;> try rfl
    apply sum_congr rfl
    intro k hk
    have hkn := mem_range.mp hk
    have sign : (-1 : ℚ) ^ (n + k) = (-1) ^ (n - k) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n - k)]
      congr 1; omega
    simp [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← pow_add, sign]
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le n),
    sum_insert (by simp)] at h
  simpa [pow_succ, neg_mul, ← sum_neg_distrib] using (eq_neg_of_add_eq_zero_left h).symm

end OMA.A001008

open OMA.A001008 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a001008.main := by
  intro m hm n
  cases n with
  | zero => simp [S_oeis_a001008.H]
  | succ n =>
    let a : ℚ := (m : ℚ) - 1
    have hd := alternating_eval (divided a (n + 1))
      (Nat.lt_succ_of_le (divided_degree a n))
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    rw [divided_at_zero, show a + 1 = (m : ℚ) by dsimp [a]; ring] at hd
    rw [one_div, ← div_eq_inv_mul, eq_div_iff hm', mul_comm, ← hd]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk0, hkn⟩ := Finset.mem_Icc.mp hk
    rw [mul_assoc (((-1 : ℚ) ^ (k + 1)) / k), ← divided_at_node m hk0 hkn]
    dsimp [a]
    field_simp
