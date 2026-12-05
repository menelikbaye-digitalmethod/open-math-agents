import OMAStatements.S_oeis_a337390

-- Proof of OEIS A337390 conjecture:
-- a(n) = [x^n] ((1 + x^2)*(1 + x)^2/(1 - x)^2)^n
-- and the equivalent binomial double sum.

namespace OMA.P_oeis_a337390

open OMA.S_oeis_a337390 PowerSeries Finset

private noncomputable def W : PowerSeries ℚ := (1 - X)⁻¹

private lemma hW : (1 - X) * W = 1 := PowerSeries.mul_inv_cancel _ (by simp)

private lemma cW : constantCoeff W = 1 := by
  have h := congrArg constantCoeff hW
  simpa using h

private noncomputable def c (u m : ℕ) : ℚ :=
  coeff u ((1 + X) ^ (2 * u + 2 * m) * W ^ (2 * m))

private noncomputable def t (u m : ℕ) : ℚ :=
  ((2 * (u + m)).choose (u + m) * (u + m).choose m : ℚ) / (2 * m).choose m

private lemma coeff_onePlusX_pow (N j : ℕ) : coeff j ((1 + X : PowerSeries ℚ) ^ N) = N.choose j := by
  have : ((1 + X : PowerSeries ℚ) ^ N) = (((1 + Polynomial.X : Polynomial ℚ) ^ N : Polynomial ℚ) :
      PowerSeries ℚ) := by
    simp [Polynomial.coe_pow]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma c_zero_left (m : ℕ) : c 0 m = 1 := by
  simp [c, cW]

private lemma c_zero_right (u : ℕ) : c u 0 = (2 * u).choose u := by
  simp [c, coeff_onePlusX_pow]

private lemma c_rec (u m : ℕ) : c (u + 1) (m + 1) = c (u + 1) m + 4 * c u (m + 1) := by
  unfold c
  have key : (1 + X : PowerSeries ℚ) ^ (2 * (u + 1) + 2 * (m + 1)) * W ^ (2 * (m + 1)) =
      (1 + X) ^ (2 * (u + 1) + 2 * m) * W ^ (2 * m) +
      X * (4 * ((1 + X) ^ (2 * u + 2 * (m + 1)) * W ^ (2 * (m + 1)))) := by
    have e1 : 2 * (u + 1) + 2 * (m + 1) = (2 * u + 2 * m + 2) + 2 := by ring
    have e2 : 2 * (u + 1) + 2 * m = 2 * u + 2 * m + 2 := by ring
    have e3 : 2 * u + 2 * (m + 1) = 2 * u + 2 * m + 2 := by ring
    have e4 : W ^ (2 * m) = W ^ (2 * (m + 1)) * (1 - X) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, mul_assoc, ← mul_pow, mul_comm W, hW,
        one_pow, mul_one]
    rw [e1, e2, e3, e4, pow_add]
    ring
  rw [key, map_add, coeff_succ_X_mul, show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm,
    coeff_C_mul]

private lemma t_zero_left (m : ℕ) : t 0 m = 1 := by
  unfold t; rw [zero_add, Nat.choose_self]
  have : ((2 * m).choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [Nat.cast_one, mul_one, div_self this]

private lemma t_zero_right (u : ℕ) : t u 0 = (2 * u).choose u := by
  simp [t]

private lemma cb_succ (n : ℕ) :
    ((n + 1).centralBinom : ℚ) = 2 * (2 * n + 1) * n.centralBinom / (n + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.succ_mul_centralBinom_succ n
  exact_mod_cast (by rw [mul_comm]; exact this)

private lemma a_rec (n i : ℕ) (hi : i ≤ n) :
    ((2 * (n + 1)).choose (n + 1) * (n + 1).choose (i + 1) : ℚ) / (2 * (i + 1)).choose (i + 1) =
    ((2 * n).choose n * n.choose i : ℚ) / (2 * i).choose i +
      4 * (((2 * n).choose n * n.choose (i + 1) : ℚ) / (2 * (i + 1)).choose (i + 1)) := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  rw [cb_succ, cb_succ]
  have f2 : ((n + 1).choose (i + 1) : ℚ) = (n + 1) * n.choose i / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  have f4 : (n.choose (i + 1) : ℚ) = n.choose i * (n - i) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.choose_succ_right_eq n i
    have h' : ((n - i : ℕ) : ℚ) = n - i := by push_cast [Nat.cast_sub hi]; ring
    rw [← h']; exact_mod_cast this
  rw [f2, f4]
  have h1 : (i.centralBinom : ℚ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero i
  field_simp
  ring

private lemma t_rec (u m : ℕ) : t (u + 1) (m + 1) = t (u + 1) m + 4 * t u (m + 1) := by
  unfold t
  rw [show u + 1 + (m + 1) = (u + 1 + m) + 1 by ring, show u + (m + 1) = u + 1 + m by ring]
  exact a_rec (u + 1 + m) m (by omega)

private lemma c_eq_t : ∀ u m : ℕ, c u m = t u m
  | 0, m => by rw [c_zero_left, t_zero_left]
  | u + 1, 0 => by rw [c_zero_right, t_zero_right]
  | u + 1, m + 1 => by rw [c_rec, t_rec, c_eq_t (u + 1) m, c_eq_t u (m + 1)]

private lemma F_eq : F = (C (2 : ℚ) * X + (1 - X) ^ 2) * ((1 + X) ^ 2 * W ^ 2) := by
  have hinv : ((1 - X : PowerSeries ℚ) ^ 2)⁻¹ = W ^ 2 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← mul_pow, mul_comm, hW, one_pow]
  unfold F
  rw [hinv, map_ofNat]
  ring

private lemma F_pow_decomp (n : ℕ) : F ^ n = ∑ m ∈ range (n + 1),
    C ((n.choose m : ℚ) * (2 : ℚ) ^ m) * (X ^ m * ((1 + X) ^ (2 * (n - m) + 2 * m) * W ^ (2 * m))) := by
  rw [F_eq, mul_pow, add_pow, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have hW2 : (1 - X : PowerSeries ℚ) ^ (2 * (n - m)) * W ^ (2 * (n - m)) = 1 := by
    rw [← mul_pow, hW, one_pow]
  rw [show 2 * (n - m) + 2 * m = 2 * n by omega]
  rw [show ((1 + X : PowerSeries ℚ) ^ 2 * W ^ 2) ^ n = (1 + X) ^ (2 * n) * W ^ (2 * n) by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]]
  rw [show W ^ (2 * n) = W ^ (2 * (n - m)) * W ^ (2 * m) by rw [← pow_add]; congr 1; omega]
  rw [map_mul, map_pow, map_natCast C (n.choose m), mul_pow (C (2 : ℚ)) X m, ← pow_mul,
    mul_comm 2 (n - m)]
  linear_combination ((n.choose m : PowerSeries ℚ) * C (2 : ℚ) ^ m * X ^ m * (1 + X) ^ (2 * n) *
    W ^ (2 * m)) * hW2

private lemma ident (n m : ℕ) (h : m ≤ n) :
    (n.choose m : ℚ) * t (n - m) m = (2 * (n - m)).choose (n - m) * (2 * n).choose (2 * (n - m)) := by
  unfold t
  rw [show n - m + m = n by omega]
  rw [Nat.cast_choose ℚ h, Nat.cast_choose ℚ (show n ≤ 2 * n by omega),
    Nat.cast_choose ℚ (show m ≤ 2 * m by omega), Nat.cast_choose ℚ (show n - m ≤ 2 * (n - m) by omega),
    Nat.cast_choose ℚ (show 2 * (n - m) ≤ 2 * n by omega)]
  rw [show 2 * n - n = n by omega, show 2 * m - m = m by omega,
    show 2 * (n - m) - (n - m) = n - m by omega, show 2 * n - 2 * (n - m) = 2 * m by omega]
  have := Nat.factorial_ne_zero
  field_simp

private lemma part1 (n : ℕ) : (a n : ℚ) = coeff n (F ^ n) := by
  rw [F_pow_decomp, map_sum]
  have hterm : ∀ m ∈ range (n + 1), coeff n (C ((n.choose m : ℚ) * (2 : ℚ) ^ m) *
      (X ^ m * ((1 + X) ^ (2 * (n - m) + 2 * m) * W ^ (2 * m)))) =
      (2 : ℚ) ^ m * ((2 * (n - m)).choose (n - m) * (2 * n).choose (2 * (n - m))) := by
    intro m hm
    rw [mem_range] at hm
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    have : coeff (n - m) ((1 + X) ^ (2 * (n - m) + 2 * m) * W ^ (2 * m)) = c (n - m) m := rfl
    rw [this, c_eq_t, mul_assoc, ← ident n m (by omega)]
    ring
  rw [sum_congr rfl hterm]
  unfold a
  push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  ring

private lemma coeff_W_pow (M r : ℕ) : coeff r (W ^ (M + 1)) = ((M + r).choose r : ℚ) := by
  induction M generalizing r with
  | zero =>
    simp only [zero_add, pow_one, Nat.choose_self, Nat.cast_one]
    induction r with
    | zero => rw [coeff_zero_eq_constantCoeff]; exact cW
    | succ r ih =>
      have h0 : coeff (r + 1) ((1 - X) * W) = 0 := by
        rw [hW]
        simp
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, sub_eq_zero] at h0
      exact h0.trans ih
  | succ M ih =>
    induction r with
    | zero =>
      simp [cW]
    | succ r ihr =>
      have hmul : (1 - X) * W ^ (M + 2) = W ^ (M + 1) := by
        rw [show M + 2 = 1 + (M + 1) by ring, pow_add, pow_one, ← mul_assoc, hW, one_mul]
      have hcoef := congrArg (coeff (r + 1)) hmul
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at hcoef
      have heq : coeff (r + 1) (W ^ (M + 2)) = coeff r (W ^ (M + 2)) + coeff (r + 1) (W ^ (M + 1)) := by
        linarith
      rw [heq, ihr, ih (r + 1)]
      have hpas : (M + 1 + (r + 1)).choose (r + 1) =
          (M + 1 + r).choose r + (M + (r + 1)).choose (r + 1) := by
        rw [show M + 1 + (r + 1) = (M + 1 + r) + 1 by ring, Nat.choose_succ_succ',
          show M + 1 + r = M + (r + 1) by ring, add_comm]
      rw [hpas]
      push_cast
      rfl

private lemma part2 (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - 2 * k),
      n.choose k * (2 * n).choose j * (3 * n - 2 * k - j - 1).choose (n - 2 * k - j) := by
  by_cases hn : n = 0
  · subst hn
    simp [a]
  have hn1 : 1 ≤ n := by omega
  have ha_q : (a n : ℚ) = coeff n (F ^ n) := part1 n
  have hF_pow_eq : F ^ n = (1 + X ^ 2) ^ n * ((1 + X) ^ (2 * n) * W ^ (2 * n)) := by
    have hinv : ((1 - X : PowerSeries ℚ) ^ 2)⁻¹ = W ^ 2 := by
      symm
      rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← mul_pow, mul_comm, hW, one_pow]
    have hF1 : F = (1 + X ^ 2) * ((1 + X) ^ 2 * W ^ 2) := by
      unfold F
      rw [hinv]
      ring
    rw [hF1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  have h1 : (1 + X ^ 2 : PowerSeries ℚ) ^ n =
      ∑ k ∈ range (n + 1), C (n.choose k : ℚ) * X ^ (2 * k) := by
    rw [add_comm (1 : PowerSeries ℚ) (X ^ 2), add_pow]
    apply sum_congr rfl
    intro k _
    rw [one_pow, mul_one, ← pow_mul, ← map_natCast C (n.choose k)]
    ring
  have h2 : (1 + X : PowerSeries ℚ) ^ (2 * n) =
      ∑ j ∈ range (2 * n + 1), C ((2 * n).choose j : ℚ) * X ^ j := by
    rw [add_comm (1 : PowerSeries ℚ) X, add_pow]
    apply sum_congr rfl
    intro j _
    rw [one_pow, mul_one, ← map_natCast C ((2 * n).choose j)]
    ring
  rw [hF_pow_eq, h1, sum_mul, map_sum] at ha_q
  have houter : ∀ k ∈ range (n + 1),
      coeff n (C (n.choose k : ℚ) * X ^ (2 * k) * ((1 + X) ^ (2 * n) * W ^ (2 * n))) =
      ∑ j ∈ range (n + 1 - 2 * k),
        ((n.choose k * (2 * n).choose j * (3 * n - 2 * k - j - 1).choose (n - 2 * k - j) : ℕ) : ℚ) := by
    intro k hk
    rw [mem_range] at hk
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h2k : 2 * k ≤ n
    · rw [if_pos h2k]
      set m := n - 2 * k
      have hm_le : m ≤ 2 * n := by omega
      rw [h2, sum_mul, map_sum]
      have hinner : ∀ j ∈ range (2 * n + 1),
          coeff m (C ((2 * n).choose j : ℚ) * X ^ j * W ^ (2 * n)) =
          if j ≤ m then ((2 * n).choose j : ℚ) * ((2 * n - 1 + (m - j)).choose (m - j) : ℚ)
          else 0 := by
        intro j _
        rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        split_ifs with hjm
        · congr 1
          have hW_pow := coeff_W_pow (2 * n - 1) (m - j)
          rwa [show 2 * n - 1 + 1 = 2 * n by omega] at hW_pow
        · rw [mul_zero]
      rw [sum_congr rfl hinner, ← sum_filter]
      have hfilt : (range (2 * n + 1)).filter (fun j => j ≤ m) = range (m + 1) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [hfilt, show n + 1 - 2 * k = m + 1 by omega, mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [show 2 * n - 1 + (m - j) = 3 * n - 2 * k - j - 1 by omega]
      push_cast
      ring
    · rw [if_neg h2k, mul_zero, show n + 1 - 2 * k = 0 by omega, range_zero, sum_empty]
  rw [sum_congr rfl houter] at ha_q
  exact_mod_cast ha_q

private lemma solution_main : ∀ n : ℕ,
    (a n : ℚ) = coeff n (F ^ n) ∧
    a n = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - 2 * k),
      n.choose k * (2 * n).choose j * (3 * n - 2 * k - j - 1).choose (n - 2 * k - j) :=
  fun n => ⟨part1 n, part2 n⟩

end OMA.P_oeis_a337390

theorem OMA.solution : type_of% @OMA.S_oeis_a337390.main := OMA.P_oeis_a337390.solution_main
