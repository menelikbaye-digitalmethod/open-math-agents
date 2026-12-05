import OMAStatements.S_oeis_a364648

namespace ProofA364648

open OMA.S_oeis_a364648

/-! ### 1. Golden ratio constants, Fibonacci and Lucas identities -/

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def alpha : ℝ := (Real.sqrt 5 - 1) / 2

private lemma sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt5_pos : (0 : ℝ) < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  nlinarith only [sq_sqrt5, sqrt5_pos]

private lemma phi_mul_alpha : phi * alpha = 1 := by
  unfold phi alpha
  nlinarith only [sq_sqrt5]

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith only [sq_sqrt5]

private lemma alpha_sq : alpha ^ 2 = 1 - alpha := by
  unfold alpha
  nlinarith only [sq_sqrt5]

private lemma alpha_cube : alpha ^ 3 = 2 * alpha - 1 := by
  have h2 : alpha ^ 2 = 1 - alpha := alpha_sq
  calc alpha ^ 3 = alpha * alpha ^ 2 := by ring
    _ = alpha * (1 - alpha) := by rw [h2]
    _ = alpha - alpha ^ 2 := by ring
    _ = alpha - (1 - alpha) := by rw [h2]
    _ = 2 * alpha - 1 := by ring

private lemma phi_sub_alpha : phi - alpha = 1 := by
  unfold phi alpha; ring

private lemma phi_add_alpha : phi + alpha = Real.sqrt 5 := by
  unfold phi alpha; ring

private lemma alpha_pos : (0 : ℝ) < alpha := by
  unfold alpha
  linarith [sqrt5_gt_two]

private lemma alpha_gt_half : (1 / 2 : ℝ) < alpha := by
  unfold alpha
  linarith [sqrt5_gt_two]

private lemma alpha_lt_two_thirds : alpha < 2 / 3 := by
  unfold alpha
  nlinarith only [sq_sqrt5, sqrt5_pos]

private lemma alpha_lt_one : alpha < 1 := by
  linarith [alpha_lt_two_thirds]

private lemma alpha_sq_lt_half : alpha ^ 2 < 1 / 2 := by
  rw [alpha_sq]
  linarith [alpha_gt_half]

private lemma alpha_pow_pos (k : ℕ) : (0 : ℝ) < alpha ^ k :=
  pow_pos alpha_pos k

private lemma alpha_pow_lt_one {k : ℕ} (hk : 1 ≤ k) : alpha ^ k < 1 :=
  pow_lt_one₀ alpha_pos.le alpha_lt_one (by omega)

private lemma alpha_pow_strictAnti {a b : ℕ} (h : a < b) : alpha ^ b < alpha ^ a :=
  pow_lt_pow_right_of_lt_one₀ alpha_pos alpha_lt_one h

private lemma alpha_pow_anti {a b : ℕ} (h : a ≤ b) : alpha ^ b ≤ alpha ^ a :=
  pow_le_pow_of_le_one alpha_pos.le alpha_lt_one.le h

private lemma alpha_pow_six_lt : alpha ^ 6 < 1 / 10 := by
  have h : alpha ^ 6 < (2 / 3 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ alpha_lt_two_thirds alpha_pos.le (by norm_num)
  linarith [show ((2 / 3 : ℝ) ^ 6) = 64 / 729 by norm_num]

private lemma phi_pow_mul_alpha_pow (k : ℕ) : phi ^ k * alpha ^ k = 1 := by
  rw [← mul_pow, phi_mul_alpha, one_pow]

private lemma alpha_irrational (p q : ℤ) (hq : q ≠ 0) : (q : ℝ) * alpha ≠ (p : ℝ) := by
  intro h
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have h5 : Real.sqrt 5 = (((2 * p + q : ℤ) : ℚ) / (q : ℚ) : ℚ) := by
    push_cast
    unfold alpha at h
    field_simp [hqR]
    linarith
  have hirr : Irrational (Real.sqrt 5) := by
    simpa using (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5))
  exact hirr ⟨((2 * p + q : ℤ) : ℚ) / (q : ℚ), h5.symm⟩

private lemma fib_vals :
    Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧
    Nat.fib 6 = 8 ∧ Nat.fib 9 = 34 ∧ Nat.fib 12 = 144 := by
  have h2 : Nat.fib 2 = 1 := by rw [Nat.fib_add_two]; simp
  have h3 : Nat.fib 3 = 2 := by rw [Nat.fib_add_two, h2]; simp
  have h4 : Nat.fib 4 = 3 := by rw [Nat.fib_add_two, h2, h3]
  have h5 : Nat.fib 5 = 5 := by rw [Nat.fib_add_two, h3, h4]
  have h6 : Nat.fib 6 = 8 := by rw [Nat.fib_add_two, h4, h5]
  have h7 : Nat.fib 7 = 13 := by rw [Nat.fib_add_two, h5, h6]
  have h8 : Nat.fib 8 = 21 := by rw [Nat.fib_add_two, h6, h7]
  have h9 : Nat.fib 9 = 34 := by rw [Nat.fib_add_two, h7, h8]
  have h10 : Nat.fib 10 = 55 := by rw [Nat.fib_add_two, h8, h9]
  have h11 : Nat.fib 11 = 89 := by rw [Nat.fib_add_two, h9, h10]
  have h12 : Nat.fib 12 = 144 := by rw [Nat.fib_add_two, h10, h11]
  exact ⟨h2, h3, h4, h5, h6, h9, h12⟩

private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (k + 2) => lucas (k + 1) + lucas k

private lemma lucas_pos (k : ℕ) : 1 ≤ lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas]
  | one => simp [lucas]
  | more k ih0 ih1 => simp [lucas]; omega

private lemma fib_binet (k : ℕ) :
    (Nat.fib k : ℝ) * Real.sqrt 5 = phi ^ k - (-alpha) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one, sub_neg_eq_add]
    exact phi_add_alpha.symm
  | more k ih0 ih1 =>
    rw [Nat.fib_add_two]
    push_cast
    have hphi : phi ^ (k + 2) = phi ^ (k + 1) + phi ^ k := by
      calc phi ^ (k + 2) = phi ^ k * phi ^ 2 := by ring
        _ = phi ^ k * (phi + 1) := by rw [phi_sq]
        _ = phi ^ (k + 1) + phi ^ k := by ring
    have halpha : (-alpha) ^ (k + 2) = (-alpha) ^ (k + 1) + (-alpha) ^ k := by
      calc (-alpha) ^ (k + 2) = (-alpha) ^ k * alpha ^ 2 := by ring
        _ = (-alpha) ^ k * (1 - alpha) := by rw [alpha_sq]
        _ = (-alpha) ^ (k + 1) + (-alpha) ^ k := by ring
    linarith

private lemma lucas_binet (k : ℕ) :
    (lucas k : ℝ) = phi ^ k + (-alpha) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas]; norm_num
  | one =>
    simp only [lucas, Nat.cast_one, pow_one]
    linarith [phi_sub_alpha]
  | more k ih0 ih1 =>
    simp only [lucas, Nat.cast_add]
    have hphi : phi ^ (k + 2) = phi ^ (k + 1) + phi ^ k := by
      calc phi ^ (k + 2) = phi ^ k * phi ^ 2 := by ring
        _ = phi ^ k * (phi + 1) := by rw [phi_sq]
        _ = phi ^ (k + 1) + phi ^ k := by ring
    have halpha : (-alpha) ^ (k + 2) = (-alpha) ^ (k + 1) + (-alpha) ^ k := by
      calc (-alpha) ^ (k + 2) = (-alpha) ^ k * alpha ^ 2 := by ring
        _ = (-alpha) ^ k * (1 - alpha) := by rw [alpha_sq]
        _ = (-alpha) ^ (k + 1) + (-alpha) ^ k := by ring
    linarith

private lemma fib_mul_alpha_pow (k : ℕ) :
    (Nat.fib k : ℝ) * alpha ^ k * Real.sqrt 5 = 1 - (-1 : ℝ) ^ k * alpha ^ (2 * k) := by
  calc (Nat.fib k : ℝ) * alpha ^ k * Real.sqrt 5
      = ((Nat.fib k : ℝ) * Real.sqrt 5) * alpha ^ k := by ring
    _ = (phi ^ k - (-alpha) ^ k) * alpha ^ k := by rw [fib_binet]
    _ = phi ^ k * alpha ^ k - (-alpha) ^ k * alpha ^ k := by ring
    _ = 1 - (-1 : ℝ) ^ k * alpha ^ (2 * k) := by
        rw [phi_pow_mul_alpha_pow]
        congr 1
        rw [neg_eq_neg_one_mul, mul_pow]
        ring

private lemma fib_succ_mul_alpha (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) * alpha - (Nat.fib k : ℝ) = (-1 : ℝ) ^ k * alpha ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two]
    push_cast
    have h2 : alpha ^ 2 = 1 - alpha := alpha_sq
    calc ((Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ)) * alpha - (Nat.fib (k + 1) : ℝ)
        = (Nat.fib k : ℝ) * alpha - (Nat.fib (k + 1) : ℝ) * (1 - alpha) := by ring
      _ = (Nat.fib k : ℝ) * alpha - (Nat.fib (k + 1) : ℝ) * alpha ^ 2 := by rw [h2]
      _ = -alpha * ((Nat.fib (k + 1) : ℝ) * alpha - (Nat.fib k : ℝ)) := by ring
      _ = -alpha * ((-1 : ℝ) ^ k * alpha ^ (k + 1)) := by rw [ih]
      _ = (-1 : ℝ) ^ (k + 1) * alpha ^ (k + 2) := by ring

private lemma fib_cassini (k : ℕ) :
    (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (Nat.fib (k + 3) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    calc (Nat.fib (k + 2) : ℤ) ^ 2 - (Nat.fib (k + 3) : ℤ) * (Nat.fib (k + 1) : ℤ)
        = -((Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ)) := by
          rw [h1, h2]; ring
      _ = -((-1 : ℤ) ^ k) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1) := by ring

private lemma fib_dvd_of_mul_eq {k : ℕ} {a b : ℤ}
    (h : a * (Nat.fib (k + 1) : ℤ) = b * (Nat.fib k : ℤ)) :
    (Nat.fib (k + 1) : ℤ) ∣ b := by
  have hc := fib_cassini k
  have hmul : (-1 : ℤ) ^ k * b =
      (Nat.fib (k + 1) : ℤ) * (b * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 2) : ℤ) * a) := by
    calc (-1 : ℤ) ^ k * b
        = ((Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ)) * b := by rw [hc]
      _ = b * (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib (k + 2) : ℤ) * (b * (Nat.fib k : ℤ)) := by ring
      _ = b * (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib (k + 2) : ℤ) * (a * (Nat.fib (k + 1) : ℤ)) := by rw [h]
      _ = (Nat.fib (k + 1) : ℤ) * (b * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 2) : ℤ) * a) := by ring
  refine ⟨(-1 : ℤ) ^ k * (b * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 2) : ℤ) * a), ?_⟩
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc b = 1 * b := by ring
    _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * b := by rw [hsq]
    _ = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * b) := by ring
    _ = (-1 : ℤ) ^ k * ((Nat.fib (k + 1) : ℤ) *
          (b * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 2) : ℤ) * a)) := by rw [hmul]
    _ = (Nat.fib (k + 1) : ℤ) *
          ((-1 : ℤ) ^ k * (b * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 2) : ℤ) * a)) := by ring

private lemma int_eq_neg_one_of_mul {b c q : ℤ}
    (hb : 0 < b) (h1 : -2 * b < c) (h2 : c < 0) (hq : c = b * q) : q = -1 := by
  nlinarith only [hb, h1, h2, hq]

private lemma int_eq_zero_of_mul {b c q : ℤ}
    (hb : 0 < b) (h1 : -b < c) (h2 : c < b) (hq : c = b * q) : q = 0 := by
  nlinarith only [hb, h1, h2, hq]

private lemma int_eq_one_of_bounds {D : ℤ} (h0 : (0 : ℝ) < (D : ℝ)) (h2 : (D : ℝ) < 2) :
    D = 1 := by
  have hge1 : 1 ≤ D := by
    by_contra h
    have : (D : ℝ) ≤ 0 := by exact_mod_cast (by omega : D ≤ 0)
    linarith
  have hle1 : D ≤ 1 := by
    by_contra h
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
    linarith
  omega

private lemma fib_mod_two_add_three (k : ℕ) : Nat.fib (k + 3) % 2 = Nat.fib k % 2 := by
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  omega

private lemma fib_mul_three_even (m : ℕ) : 2 ∣ Nat.fib (3 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Nat.fib (3 * (m + 1)) % 2 = Nat.fib (3 * m) % 2 := by
      simpa [mul_add] using fib_mod_two_add_three (3 * m)
    omega

private lemma fib_mul_three_add_one_odd (m : ℕ) : Nat.fib (3 * m + 1) % 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Nat.fib (3 * m + 1 + 3) % 2 = Nat.fib (3 * m + 1) % 2 :=
      fib_mod_two_add_three (3 * m + 1)
    have hEq : 3 * (m + 1) + 1 = 3 * m + 1 + 3 := by omega
    rw [hEq, h, ih]

private lemma fib_mul_three_add_two_odd (m : ℕ) : Nat.fib (3 * m + 2) % 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Nat.fib (3 * m + 2 + 3) % 2 = Nat.fib (3 * m + 2) % 2 :=
      fib_mod_two_add_three (3 * m + 2)
    have hEq : 3 * (m + 1) + 2 = 3 * m + 2 + 3 := by omega
    rw [hEq, h, ih]

private lemma lucas_mod_two_add_three (k : ℕ) : lucas (k + 3) % 2 = lucas k % 2 := by
  have h1 : lucas (k + 3) = lucas (k + 2) + lucas (k + 1) := rfl
  have h2 : lucas (k + 2) = lucas (k + 1) + lucas k := rfl
  omega

private lemma lucas_mul_three_even (m : ℕ) : 2 ∣ lucas (3 * m) := by
  induction m with
  | zero => simp [lucas]
  | succ m ih =>
    have h : lucas (3 * (m + 1)) % 2 = lucas (3 * m) % 2 := by
      simpa [mul_add] using lucas_mod_two_add_three (3 * m)
    omega

private lemma fib_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Nat.fib k :=
  Nat.fib_pos.mpr hk

private lemma fib_lt_succ {k : ℕ} (hk : 2 ≤ k) : Nat.fib k < Nat.fib (k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have h1 : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hpos : 0 < Nat.fib m := fib_pos_of_pos (by omega)
    omega

/-! ### 2. Determinant no-hit lemmas, numeric bounds, and Sturmian characterization -/

private lemma no_upper_approx (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ Nat.fib m) (p : ℤ) :
    ¬ (0 < (p : ℝ) - (r : ℝ) * alpha ∧ (p : ℝ) - (r : ℝ) * alpha < alpha ^ m) := by
  rintro ⟨hlo, hhi⟩
  obtain ⟨t, rfl⟩ := hodd
  have ht : 1 ≤ t := by omega
  have hfib : (Nat.fib (2 * t + 1) : ℝ) * alpha - (Nat.fib (2 * t) : ℝ) = alpha ^ (2 * t + 1) := by
    simpa [pow_mul] using fib_succ_mul_alpha (2 * t)
  set D : ℤ := p * (Nat.fib (2 * t + 1) : ℤ) - (r : ℤ) * (Nat.fib (2 * t) : ℤ)
  have hDR : (D : ℝ) = (Nat.fib (2 * t + 1) : ℝ) * ((p : ℝ) - (r : ℝ) * alpha) +
      (r : ℝ) * alpha ^ (2 * t + 1) := by
    rw [← hfib]; push_cast [D]; ring
  have hFpos : (0 : ℝ) < (Nat.fib (2 * t + 1) : ℝ) := by
    exact_mod_cast fib_pos_of_pos (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    rw [hDR]
    have h1 := mul_pos hFpos hlo
    have h2 := mul_pos hrpos (alpha_pow_pos (2 * t + 1))
    linarith
  have hrle : (r : ℝ) ≤ (Nat.fib (2 * t + 1) : ℝ) := by exact_mod_cast hr2
  have hDlt : (D : ℝ) < 2 * ((Nat.fib (2 * t + 1) : ℝ) * alpha ^ (2 * t + 1)) := by
    rw [hDR]
    have h1 := mul_lt_mul_of_pos_left hhi hFpos
    have h2 := mul_le_mul_of_nonneg_right hrle (alpha_pow_pos (2 * t + 1)).le
    linarith
  have hbin : (Nat.fib (2 * t + 1) : ℝ) * alpha ^ (2 * t + 1) * Real.sqrt 5 =
      1 + alpha ^ (2 * (2 * t + 1)) := by
    have h := fib_mul_alpha_pow (2 * t + 1)
    have hneg : (-1 : ℝ) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hneg] at h
    linarith
  have ha6 : alpha ^ (2 * (2 * t + 1)) < 1 / 10 :=
    lt_of_le_of_lt (alpha_pow_anti (by omega)) alpha_pow_six_lt
  have hbound : 2 * ((Nat.fib (2 * t + 1) : ℝ) * alpha ^ (2 * t + 1)) < 1 := by
    nlinarith only [hbin, ha6, sq_sqrt5, sqrt5_pos]
  have hDlt1 : (D : ℝ) < 1 := lt_trans hDlt hbound
  have hD1 : (1 : ℤ) ≤ D := by
    by_contra h
    have : (D : ℝ) ≤ 0 := by exact_mod_cast (by omega : D ≤ 0)
    linarith
  have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  linarith

private lemma no_lower_approx (m : ℕ) (hm : 3 ≤ m) (heven : Even m)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ Nat.fib m) (p : ℤ) :
    ¬ (0 < (r : ℝ) * alpha - (p : ℝ) ∧ (r : ℝ) * alpha - (p : ℝ) < alpha ^ m) := by
  rintro ⟨hlo, hhi⟩
  obtain ⟨t, rfl⟩ := heven
  have ht : 2 ≤ t := by omega
  have hfib : (Nat.fib (t + t - 1) : ℝ) - (Nat.fib (t + t) : ℝ) * alpha = alpha ^ (t + t) := by
    have h := fib_succ_mul_alpha (2 * t - 1)
    have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
    rw [hodd.neg_one_pow] at h
    have hEq1 : 2 * t - 1 + 1 = t + t := by omega
    have hEq2 : 2 * t - 1 = t + t - 1 := by omega
    rw [hEq1, hEq2] at h
    linarith
  set D : ℤ := (r : ℤ) * (Nat.fib (t + t - 1) : ℤ) - p * (Nat.fib (t + t) : ℤ)
  have hDR : (D : ℝ) = (Nat.fib (t + t) : ℝ) * ((r : ℝ) * alpha - (p : ℝ)) +
      (r : ℝ) * alpha ^ (t + t) := by
    rw [← hfib]; push_cast [D]; ring
  have hFpos : (0 : ℝ) < (Nat.fib (t + t) : ℝ) := by
    exact_mod_cast fib_pos_of_pos (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    rw [hDR]
    have h1 := mul_pos hFpos hlo
    have h2 := mul_pos hrpos (alpha_pow_pos (t + t))
    linarith
  have hrle : (r : ℝ) ≤ (Nat.fib (t + t) : ℝ) := by exact_mod_cast hr2
  have hDlt : (D : ℝ) < 2 * ((Nat.fib (t + t) : ℝ) * alpha ^ (t + t)) := by
    rw [hDR]
    have h1 := mul_lt_mul_of_pos_left hhi hFpos
    have h2 := mul_le_mul_of_nonneg_right hrle (alpha_pow_pos (t + t)).le
    linarith
  have hbin : (Nat.fib (t + t) : ℝ) * alpha ^ (t + t) * Real.sqrt 5 =
      1 - alpha ^ (2 * (t + t)) := by
    have h := fib_mul_alpha_pow (t + t)
    have hev : Even (t + t) := ⟨t, rfl⟩
    rw [hev.neg_one_pow] at h
    linarith
  have ha : 0 < alpha ^ (2 * (t + t)) := alpha_pow_pos _
  have hbound : 2 * ((Nat.fib (t + t) : ℝ) * alpha ^ (t + t)) < 1 := by
    nlinarith only [hbin, ha, sq_sqrt5, sqrt5_pos]
  have hDlt1 : (D : ℝ) < 1 := lt_trans hDlt hbound
  have hD1 : (1 : ℤ) ≤ D := by
    by_contra h
    have : (D : ℝ) ≤ 0 := by exact_mod_cast (by omega : D ≤ 0)
    linarith
  have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  linarith

private lemma bound_1a (n : ℕ) (hn : 0 < n) :
    (Nat.fib (4 * n + 1) : ℝ) * alpha ^ (4 * n - 1) < 2 := by
  have hbin := fib_mul_alpha_pow (4 * n + 1)
  have hodd : Odd (4 * n + 1) := ⟨2 * n, by omega⟩
  rw [hodd.neg_one_pow] at hbin
  have hpow : alpha ^ (4 * n - 1) = phi ^ 2 * alpha ^ (4 * n + 1) := by
    have hEq : 4 * n + 1 = (4 * n - 1) + 2 := by omega
    rw [hEq, pow_add]
    calc alpha ^ (4 * n - 1) = alpha ^ (4 * n - 1) * (phi ^ 2 * alpha ^ 2) := by
          rw [phi_pow_mul_alpha_pow 2, mul_one]
      _ = phi ^ 2 * (alpha ^ (4 * n - 1) * alpha ^ 2) := by ring
  have hmul : (Nat.fib (4 * n + 1) : ℝ) * alpha ^ (4 * n - 1) * Real.sqrt 5 =
      phi ^ 2 * (1 + alpha ^ (2 * (4 * n + 1))) := by
    rw [hpow]
    calc (Nat.fib (4 * n + 1) : ℝ) * (phi ^ 2 * alpha ^ (4 * n + 1)) * Real.sqrt 5
        = phi ^ 2 * ((Nat.fib (4 * n + 1) : ℝ) * alpha ^ (4 * n + 1) * Real.sqrt 5) := by ring
      _ = phi ^ 2 * (1 - -1 * alpha ^ (2 * (4 * n + 1))) := by rw [hbin]
      _ = phi ^ 2 * (1 + alpha ^ (2 * (4 * n + 1))) := by ring
  have ha6 : alpha ^ (2 * (4 * n + 1)) < 1 / 10 :=
    lt_of_le_of_lt (alpha_pow_anti (by omega)) alpha_pow_six_lt
  have hphi2 : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [phi_sq]; unfold phi; ring
  have hphi2_pos : 0 < phi ^ 2 := by rw [hphi2]; linarith [sqrt5_pos]
  nlinarith only [hmul, ha6, hphi2, hphi2_pos, sqrt5_gt_two, sqrt5_pos]

private lemma bound_1b (n : ℕ) (_hn : 0 < n) :
    (Nat.fib (2 * n + 2) : ℝ) * alpha ^ (2 * n + 1) +
      (Nat.fib (2 * n + 3) : ℝ) * alpha ^ (2 * n + 2) < 2 := by
  have hb1 := fib_mul_alpha_pow (2 * n + 2)
  have hev1 : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  rw [hev1.neg_one_pow] at hb1
  have hb2 := fib_mul_alpha_pow (2 * n + 3)
  have hodd2 : Odd (2 * n + 3) := ⟨n + 1, by omega⟩
  rw [hodd2.neg_one_pow] at hb2
  have hp1 : alpha ^ (2 * n + 1) = phi * alpha ^ (2 * n + 2) := by
    rw [pow_succ]
    calc alpha ^ (2 * n + 1) = alpha ^ (2 * n + 1) * (phi * alpha) := by
          rw [phi_mul_alpha, mul_one]
      _ = phi * (alpha ^ (2 * n + 1) * alpha) := by ring
  have hp2 : alpha ^ (2 * n + 2) = phi * alpha ^ (2 * n + 3) := by
    rw [pow_succ]
    calc alpha ^ (2 * n + 2) = alpha ^ (2 * n + 2) * (phi * alpha) := by
          rw [phi_mul_alpha, mul_one]
      _ = phi * (alpha ^ (2 * n + 2) * alpha) := by ring
  have h1 : (Nat.fib (2 * n + 2) : ℝ) * alpha ^ (2 * n + 1) * Real.sqrt 5 =
      phi * (1 - alpha ^ (2 * (2 * n + 2))) := by
    rw [hp1]
    calc (Nat.fib (2 * n + 2) : ℝ) * (phi * alpha ^ (2 * n + 2)) * Real.sqrt 5
        = phi * ((Nat.fib (2 * n + 2) : ℝ) * alpha ^ (2 * n + 2) * Real.sqrt 5) := by ring
      _ = phi * (1 - 1 * alpha ^ (2 * (2 * n + 2))) := by rw [hb1]
      _ = phi * (1 - alpha ^ (2 * (2 * n + 2))) := by ring
  have h2 : (Nat.fib (2 * n + 3) : ℝ) * alpha ^ (2 * n + 2) * Real.sqrt 5 =
      phi * (1 + alpha ^ (2 * (2 * n + 3))) := by
    rw [hp2]
    calc (Nat.fib (2 * n + 3) : ℝ) * (phi * alpha ^ (2 * n + 3)) * Real.sqrt 5
        = phi * ((Nat.fib (2 * n + 3) : ℝ) * alpha ^ (2 * n + 3) * Real.sqrt 5) := by ring
      _ = phi * (1 - -1 * alpha ^ (2 * (2 * n + 3))) := by rw [hb2]
      _ = phi * (1 + alpha ^ (2 * (2 * n + 3))) := by ring
  have hsum : ((Nat.fib (2 * n + 2) : ℝ) * alpha ^ (2 * n + 1) +
      (Nat.fib (2 * n + 3) : ℝ) * alpha ^ (2 * n + 2)) * Real.sqrt 5 =
      phi * (2 - alpha ^ (2 * (2 * n + 2)) + alpha ^ (2 * (2 * n + 3))) := by
    rw [add_mul, h1, h2]; ring
  have hdiff : alpha ^ (2 * (2 * n + 3)) < alpha ^ (2 * (2 * n + 2)) :=
    alpha_pow_strictAnti (by omega)
  have hphi_pos : 0 < phi := by unfold phi; linarith [sqrt5_pos]
  have h2phi : 2 * phi = 1 + Real.sqrt 5 := by unfold phi; ring
  nlinarith only [hsum, hdiff, hphi_pos, h2phi, sqrt5_pos, sqrt5_gt_two]

private lemma bound_2a (n : ℕ) (_hn : 0 < n) :
    (Nat.fib (6 * n + 2) : ℝ) * alpha ^ (6 * n) +
      (Nat.fib (6 * n + 3) : ℝ) * alpha ^ (6 * n + 2) < 2 := by
  have hb1 := fib_mul_alpha_pow (6 * n + 2)
  have hev1 : Even (6 * n + 2) := ⟨3 * n + 1, by omega⟩
  rw [hev1.neg_one_pow] at hb1
  have hb2 := fib_mul_alpha_pow (6 * n + 3)
  have hodd2 : Odd (6 * n + 3) := ⟨3 * n + 1, by omega⟩
  rw [hodd2.neg_one_pow] at hb2
  have hp1 : alpha ^ (6 * n) = phi ^ 2 * alpha ^ (6 * n + 2) := by
    rw [pow_add]
    calc alpha ^ (6 * n) = alpha ^ (6 * n) * (phi ^ 2 * alpha ^ 2) := by
          rw [phi_pow_mul_alpha_pow 2, mul_one]
      _ = phi ^ 2 * (alpha ^ (6 * n) * alpha ^ 2) := by ring
  have hp2 : alpha ^ (6 * n + 2) = phi * alpha ^ (6 * n + 3) := by
    rw [pow_succ]
    calc alpha ^ (6 * n + 2) = alpha ^ (6 * n + 2) * (phi * alpha) := by
          rw [phi_mul_alpha, mul_one]
      _ = phi * (alpha ^ (6 * n + 2) * alpha) := by ring
  have ht1 : phi ^ 2 * alpha ^ (2 * (6 * n + 2)) = alpha ^ (12 * n + 2) := by
    have hEq : 2 * (6 * n + 2) = 2 + (12 * n + 2) := by omega
    rw [hEq, pow_add]
    calc phi ^ 2 * (alpha ^ 2 * alpha ^ (12 * n + 2))
        = (phi ^ 2 * alpha ^ 2) * alpha ^ (12 * n + 2) := by ring
      _ = alpha ^ (12 * n + 2) := by rw [phi_pow_mul_alpha_pow 2, one_mul]
  have ht2 : phi * alpha ^ (2 * (6 * n + 3)) = alpha ^ (12 * n + 5) := by
    have hEq : 2 * (6 * n + 3) = 1 + (12 * n + 5) := by omega
    rw [hEq, pow_add, pow_one]
    calc phi * (alpha * alpha ^ (12 * n + 5))
        = (phi * alpha) * alpha ^ (12 * n + 5) := by ring
      _ = alpha ^ (12 * n + 5) := by rw [phi_mul_alpha, one_mul]
  have h1 : (Nat.fib (6 * n + 2) : ℝ) * alpha ^ (6 * n) * Real.sqrt 5 =
      phi ^ 2 - alpha ^ (12 * n + 2) := by
    rw [hp1]
    calc (Nat.fib (6 * n + 2) : ℝ) * (phi ^ 2 * alpha ^ (6 * n + 2)) * Real.sqrt 5
        = phi ^ 2 * ((Nat.fib (6 * n + 2) : ℝ) * alpha ^ (6 * n + 2) * Real.sqrt 5) := by ring
      _ = phi ^ 2 * (1 - 1 * alpha ^ (2 * (6 * n + 2))) := by rw [hb1]
      _ = phi ^ 2 - phi ^ 2 * alpha ^ (2 * (6 * n + 2)) := by ring
      _ = phi ^ 2 - alpha ^ (12 * n + 2) := by rw [ht1]
  have h2 : (Nat.fib (6 * n + 3) : ℝ) * alpha ^ (6 * n + 2) * Real.sqrt 5 =
      phi + alpha ^ (12 * n + 5) := by
    rw [hp2]
    calc (Nat.fib (6 * n + 3) : ℝ) * (phi * alpha ^ (6 * n + 3)) * Real.sqrt 5
        = phi * ((Nat.fib (6 * n + 3) : ℝ) * alpha ^ (6 * n + 3) * Real.sqrt 5) := by ring
      _ = phi * (1 - -1 * alpha ^ (2 * (6 * n + 3))) := by rw [hb2]
      _ = phi + phi * alpha ^ (2 * (6 * n + 3)) := by ring
      _ = phi + alpha ^ (12 * n + 5) := by rw [ht2]
  have hsum : ((Nat.fib (6 * n + 2) : ℝ) * alpha ^ (6 * n) +
      (Nat.fib (6 * n + 3) : ℝ) * alpha ^ (6 * n + 2)) * Real.sqrt 5 =
      phi ^ 2 + phi - alpha ^ (12 * n + 2) + alpha ^ (12 * n + 5) := by
    rw [add_mul, h1, h2]; ring
  have hdiff : alpha ^ (12 * n + 5) < alpha ^ (12 * n + 2) :=
    alpha_pow_strictAnti (by omega)
  have hphi_sum : phi ^ 2 + phi = Real.sqrt 5 + 2 := by
    rw [phi_sq]; unfold phi; ring
  nlinarith only [hsum, hdiff, hphi_sum, sqrt5_pos, sqrt5_gt_two]

private lemma bound_2b (n : ℕ) (hn : 2 ≤ n) :
    (Nat.fib (6 * n - 1) : ℝ) * alpha ^ (6 * n - 3) +
      (Nat.fib (6 * n) : ℝ) * alpha ^ (6 * n - 1) < 2 := by
  have hb1 := fib_mul_alpha_pow (6 * n - 1)
  have hodd1 : Odd (6 * n - 1) := ⟨3 * n - 1, by omega⟩
  rw [hodd1.neg_one_pow] at hb1
  have hb2 := fib_mul_alpha_pow (6 * n)
  have hev2 : Even (6 * n) := ⟨3 * n, by omega⟩
  rw [hev2.neg_one_pow] at hb2
  have hp1 : alpha ^ (6 * n - 3) = phi ^ 2 * alpha ^ (6 * n - 1) := by
    have hEq : 6 * n - 1 = (6 * n - 3) + 2 := by omega
    rw [hEq, pow_add]
    calc alpha ^ (6 * n - 3) = alpha ^ (6 * n - 3) * (phi ^ 2 * alpha ^ 2) := by
          rw [phi_pow_mul_alpha_pow 2, mul_one]
      _ = phi ^ 2 * (alpha ^ (6 * n - 3) * alpha ^ 2) := by ring
  have hp2 : alpha ^ (6 * n - 1) = phi * alpha ^ (6 * n) := by
    have hEq : 6 * n = (6 * n - 1) + 1 := by omega
    rw [hEq, pow_succ]
    calc alpha ^ (6 * n - 1) = alpha ^ (6 * n - 1) * (phi * alpha) := by
          rw [phi_mul_alpha, mul_one]
      _ = phi * (alpha ^ (6 * n - 1) * alpha) := by ring
  have ht1 : phi ^ 2 * alpha ^ (2 * (6 * n - 1)) = alpha ^ (12 * n - 4) := by
    have hEq : 2 * (6 * n - 1) = 2 + (12 * n - 4) := by omega
    rw [hEq, pow_add]
    calc phi ^ 2 * (alpha ^ 2 * alpha ^ (12 * n - 4))
        = (phi ^ 2 * alpha ^ 2) * alpha ^ (12 * n - 4) := by ring
      _ = alpha ^ (12 * n - 4) := by rw [phi_pow_mul_alpha_pow 2, one_mul]
  have ht2 : phi * alpha ^ (2 * (6 * n)) = alpha ^ (12 * n - 1) := by
    have hEq : 2 * (6 * n) = 1 + (12 * n - 1) := by omega
    rw [hEq, pow_add, pow_one]
    calc phi * (alpha * alpha ^ (12 * n - 1))
        = (phi * alpha) * alpha ^ (12 * n - 1) := by ring
      _ = alpha ^ (12 * n - 1) := by rw [phi_mul_alpha, one_mul]
  have h1 : (Nat.fib (6 * n - 1) : ℝ) * alpha ^ (6 * n - 3) * Real.sqrt 5 =
      phi ^ 2 + alpha ^ (12 * n - 4) := by
    rw [hp1]
    calc (Nat.fib (6 * n - 1) : ℝ) * (phi ^ 2 * alpha ^ (6 * n - 1)) * Real.sqrt 5
        = phi ^ 2 * ((Nat.fib (6 * n - 1) : ℝ) * alpha ^ (6 * n - 1) * Real.sqrt 5) := by ring
      _ = phi ^ 2 * (1 - -1 * alpha ^ (2 * (6 * n - 1))) := by rw [hb1]
      _ = phi ^ 2 + phi ^ 2 * alpha ^ (2 * (6 * n - 1)) := by ring
      _ = phi ^ 2 + alpha ^ (12 * n - 4) := by rw [ht1]
  have h2 : (Nat.fib (6 * n) : ℝ) * alpha ^ (6 * n - 1) * Real.sqrt 5 =
      phi - alpha ^ (12 * n - 1) := by
    rw [hp2]
    calc (Nat.fib (6 * n) : ℝ) * (phi * alpha ^ (6 * n)) * Real.sqrt 5
        = phi * ((Nat.fib (6 * n) : ℝ) * alpha ^ (6 * n) * Real.sqrt 5) := by ring
      _ = phi * (1 - 1 * alpha ^ (2 * (6 * n))) := by rw [hb2]
      _ = phi - phi * alpha ^ (2 * (6 * n)) := by ring
      _ = phi - alpha ^ (12 * n - 1) := by rw [ht2]
  have hsum : ((Nat.fib (6 * n - 1) : ℝ) * alpha ^ (6 * n - 3) +
      (Nat.fib (6 * n) : ℝ) * alpha ^ (6 * n - 1)) * Real.sqrt 5 =
      phi ^ 2 + phi + alpha ^ (12 * n - 4) - alpha ^ (12 * n - 1) := by
    rw [add_mul, h1, h2]; ring
  have ha6 : alpha ^ (12 * n - 4) < 1 / 10 :=
    lt_of_le_of_lt (alpha_pow_anti (by omega)) alpha_pow_six_lt
  have hapos : 0 < alpha ^ (12 * n - 1) := alpha_pow_pos _
  have hphi_sum : phi ^ 2 + phi = Real.sqrt 5 + 2 := by
    rw [phi_sq]; unfold phi; ring
  nlinarith only [hsum, ha6, hapos, hphi_sum, sq_sqrt5, sqrt5_pos]

private lemma fract_mul_alpha_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < Int.fract ((r : ℝ) * alpha) := by
  have hge := Int.fract_nonneg ((r : ℝ) * alpha)
  have hne : Int.fract ((r : ℝ) * alpha) ≠ 0 := by
    intro h0
    rw [Int.fract] at h0
    have heq : ((r : ℤ) : ℝ) * alpha = (⌊(r : ℝ) * alpha⌋ : ℝ) := by
      push_cast; linarith
    exact alpha_irrational ⌊(r : ℝ) * alpha⌋ (r : ℤ) (by omega) heq
  exact lt_of_le_of_ne hge hne.symm

private lemma fract_mul_alpha_ne_alpha_sq (r : ℕ) :
    Int.fract ((r + 1 : ℝ) * alpha) ≠ alpha ^ 2 := by
  intro h
  rw [Int.fract, alpha_sq] at h
  have heq : (((r + 2 : ℕ) : ℤ) : ℝ) * alpha = ((⌊(r + 1 : ℝ) * alpha⌋ + 1 : ℤ) : ℝ) := by
    push_cast; linarith
  exact alpha_irrational (⌊(r + 1 : ℝ) * alpha⌋ + 1) ((r + 2 : ℕ) : ℤ) (by omega) heq

private noncomputable def g (i : ℕ) : ℕ :=
  if Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 then 1 else 0

private lemma g_add_fib (k j : ℕ) (hj : j < Nat.fib (k + 2)) :
    g (j + Nat.fib (k + 3)) = g j := by
  unfold g
  set r := j + 1
  have hm3 : 3 ≤ k + 3 := by omega
  have hr1 : 1 ≤ r := by omega
  have hr_le_prev : r ≤ Nat.fib (k + 2) := by omega
  have hFprev_lt : Nat.fib (k + 2) < Nat.fib (k + 3) := by
    have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (k + 1) := fib_pos_of_pos (by omega)
    omega
  have hr_le : r ≤ Nat.fib (k + 3) := by omega
  have hr1_le : r + 1 ≤ Nat.fib (k + 3) := by omega
  set x := Int.fract ((r : ℝ) * alpha)
  set p : ℤ := ⌊(r : ℝ) * alpha⌋
  have hx_eq : (r : ℝ) * alpha = (p : ℝ) + x := by
    simp only [x, p, Int.fract]; ring
  have hx_pos : 0 < x := fract_mul_alpha_pos hr1
  have hx_lt1 : x < 1 := Int.fract_lt_one _
  have hx_ne : x ≠ alpha ^ 2 := by
    simpa [x, r] using fract_mul_alpha_ne_alpha_sq j
  have hfib : (Nat.fib (k + 3) : ℝ) * alpha - (Nat.fib (k + 2) : ℝ) =
      (-1 : ℝ) ^ (k + 2) * alpha ^ (k + 3) := fib_succ_mul_alpha (k + 2)
  have hshift : ((j + Nat.fib (k + 3) + 1 : ℕ) : ℝ) * alpha =
      ((p + (Nat.fib (k + 2) : ℤ) : ℤ) : ℝ) + (x + (-1 : ℝ) ^ (k + 2) * alpha ^ (k + 3)) := by
    have hrr : ((r : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast [r]; ring
    push_cast
    calc ((j : ℝ) + (Nat.fib (k + 3) : ℝ) + 1) * alpha
        = ((j : ℝ) + 1) * alpha + (Nat.fib (k + 3) : ℝ) * alpha := by ring
      _ = (r : ℝ) * alpha + (Nat.fib (k + 3) : ℝ) * alpha := by rw [← hrr]
      _ = ((p : ℝ) + x) + ((Nat.fib (k + 2) : ℝ) + (-1 : ℝ) ^ (k + 2) * alpha ^ (k + 3)) := by
          linarith [hx_eq, hfib]
      _ = ((p : ℝ) + (Nat.fib (k + 2) : ℝ)) + (x + (-1 : ℝ) ^ (k + 2) * alpha ^ (k + 3)) := by ring
  have hcast : ((j + Nat.fib (k + 3) : ℕ) : ℝ) + 1 = ((j + Nat.fib (k + 3) + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hcast2 : (j : ℝ) + 1 = (r : ℝ) := by push_cast [r]; ring
  rw [hcast, hcast2, hshift, Int.fract_intCast_add]
  change (if Int.fract (x + (-1 : ℝ) ^ (k + 2) * alpha ^ (k + 3)) < alpha ^ 2 then 1 else 0) =
      if x < alpha ^ 2 then 1 else 0
  rcases Nat.even_or_odd (k + 3) with heven | hodd
  · have hk2_odd : Odd (k + 2) := by
      obtain ⟨t, ht⟩ := heven
      exact ⟨t - 1, by omega⟩
    rw [hk2_odd.neg_one_pow]
    have hxm_pos : 0 < x - alpha ^ (k + 3) := by
      by_contra hle
      push Not at hle
      have hne : x ≠ alpha ^ (k + 3) := by
        intro heq
        have h1 : (((r + Nat.fib (k + 3) : ℕ) : ℤ) : ℝ) * alpha =
            ((p + (Nat.fib (k + 2) : ℤ) : ℤ) : ℝ) := by
          push_cast
          have hneg : (-1 : ℝ) ^ (k + 2) = -1 := hk2_odd.neg_one_pow
          rw [hneg] at hfib
          linarith
        exact alpha_irrational (p + (Nat.fib (k + 2) : ℤ))
          ((r + Nat.fib (k + 3) : ℕ) : ℤ) (by omega) h1
      have hlt : x < alpha ^ (k + 3) := lt_of_le_of_ne (by linarith) hne
      exact no_lower_approx (k + 3) hm3 heven r hr1 hr_le p ⟨by linarith, by linarith⟩
    have hxm_lt1 : x - alpha ^ (k + 3) < 1 := by
      linarith [alpha_pow_pos (k + 3)]
    have hfr : Int.fract (x + -1 * alpha ^ (k + 3)) = x - alpha ^ (k + 3) := by
      have : x + -1 * alpha ^ (k + 3) = x - alpha ^ (k + 3) := by ring
      rw [this, Int.fract_eq_self.mpr ⟨hxm_pos.le, hxm_lt1⟩]
    rw [hfr]
    have hiff : x - alpha ^ (k + 3) < alpha ^ 2 ↔ x < alpha ^ 2 := by
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have hgt : alpha ^ 2 < x := lt_of_le_of_ne hge hx_ne.symm
        apply no_lower_approx (k + 3) hm3 heven (r + 1) (by omega) hr1_le (p + 1)
        push_cast
        rw [alpha_sq] at hlt hgt
        constructor <;> linarith
      · intro hlt
        linarith [alpha_pow_pos (k + 3)]
    simp [hiff]
  · have hk2_even : Even (k + 2) := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    rw [hk2_even.neg_one_pow]
    have hxm_lt1 : x + alpha ^ (k + 3) < 1 := by
      by_contra hge
      push Not at hge
      have hne : x + alpha ^ (k + 3) ≠ 1 := by
        intro heq
        have h1 : (((r + Nat.fib (k + 3) : ℕ) : ℤ) : ℝ) * alpha =
            ((p + (Nat.fib (k + 2) : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast
          have hpos1 : (-1 : ℝ) ^ (k + 2) = 1 := hk2_even.neg_one_pow
          rw [hpos1] at hfib
          linarith
        exact alpha_irrational (p + (Nat.fib (k + 2) : ℤ) + 1)
          ((r + Nat.fib (k + 3) : ℕ) : ℤ) (by omega) h1
      have hgt : 1 < x + alpha ^ (k + 3) := lt_of_le_of_ne hge hne.symm
      apply no_upper_approx (k + 3) hm3 hodd r hr1 hr_le (p + 1)
      push_cast
      constructor <;> linarith
    have hxm_pos : 0 < x + alpha ^ (k + 3) := by
      linarith [alpha_pow_pos (k + 3)]
    have hfr : Int.fract (x + 1 * alpha ^ (k + 3)) = x + alpha ^ (k + 3) := by
      have : x + 1 * alpha ^ (k + 3) = x + alpha ^ (k + 3) := by ring
      rw [this, Int.fract_eq_self.mpr ⟨hxm_pos.le, hxm_lt1⟩]
    rw [hfr]
    have hiff : x + alpha ^ (k + 3) < alpha ^ 2 ↔ x < alpha ^ 2 := by
      constructor
      · intro hlt
        linarith [alpha_pow_pos (k + 3)]
      · intro hlt
        by_contra hge
        push Not at hge
        have hne : x + alpha ^ (k + 3) ≠ alpha ^ 2 := by
          intro heq
          have h1 : (((r + Nat.fib (k + 3) + 1 : ℕ) : ℤ) : ℝ) * alpha =
              ((p + (Nat.fib (k + 2) : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast
            have hpos1 : (-1 : ℝ) ^ (k + 2) = 1 := hk2_even.neg_one_pow
            rw [hpos1] at hfib
            rw [alpha_sq] at heq
            linarith
          exact alpha_irrational (p + (Nat.fib (k + 2) : ℤ) + 1)
            ((r + Nat.fib (k + 3) + 1 : ℕ) : ℤ) (by omega) h1
        have hgt : alpha ^ 2 < x + alpha ^ (k + 3) := lt_of_le_of_ne hge hne.symm
        apply no_upper_approx (k + 3) hm3 hodd (r + 1) (by omega) hr1_le (p + 1)
        push_cast
        rw [alpha_sq] at hlt hgt
        constructor <;> linarith
    simp [hiff]

private lemma s_length (k : ℕ) : (s k).length = Nat.fib (k + 2) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [s, fib_vals.1]
  | one => simp [s, fib_vals.2.1]
  | more k ih0 ih1 =>
    simp only [s, List.length_append, ih0, ih1]
    have h : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 2 + 1) := Nat.fib_add_two
    have heq : k + 1 + 2 = k + 2 + 1 := by omega
    rw [heq]
    omega

private lemma g_zero : g 0 = 0 := by
  unfold g
  simp only [Nat.cast_zero, zero_add, one_mul]
  rw [Int.fract_eq_self.mpr ⟨alpha_pos.le, alpha_lt_one⟩]
  have h : alpha ^ 2 < alpha := by
    rw [alpha_sq]; linarith [alpha_gt_half]
  simp [not_lt.mpr h.le]

private lemma g_one : g 1 = 1 := by
  unfold g
  have h2a : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h2a]
  have hfr : Int.fract (2 * alpha) = 2 * alpha - 1 := by
    have h1 : 2 * alpha = (1 : ℤ) + (2 * alpha - 1) := by push_cast; ring
    conv_lhs => rw [h1]
    rw [Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith [alpha_gt_half], by linarith [alpha_lt_one]⟩
  rw [hfr]
  have hlt : 2 * alpha - 1 < alpha ^ 2 := by
    rw [alpha_sq]; linarith [alpha_lt_two_thirds]
  simp [hlt]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma s_getD_eq_g (k : ℕ) : ∀ i < (s k).length, (s k).getD i 0 = g i := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro i hi
    simp [s] at hi
    subst hi
    simp [s, g_zero]
  | one =>
    intro i hi
    simp [s] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [s, g_zero]
    · simp [s, g_one]
  | more k ih0 ih1 =>
    intro i hi
    simp only [s] at hi ⊢
    by_cases hlt : i < (s (k + 1)).length
    · rw [list_getD_append_left _ _ _ _ hlt]
      exact ih1 i hlt
    · rw [list_getD_append_right _ _ _ _ (Nat.le_of_not_lt hlt)]
      have hlen1 : (s (k + 1)).length = Nat.fib (k + 3) := s_length (k + 1)
      have hlen0 : (s k).length = Nat.fib (k + 2) := s_length k
      have hsub_lt : i - (s (k + 1)).length < (s k).length := by
        simp only [List.length_append] at hi
        omega
      rw [ih0 _ hsub_lt]
      have hEq : i = (i - (s (k + 1)).length) + Nat.fib (k + 3) := by omega
      conv_rhs => rw [hEq]
      exact (g_add_fib k (i - (s (k + 1)).length) (by omega)).symm

private lemma lt_fib_add_three (i : ℕ) : i < Nat.fib (i + 3) := by
  induction i with
  | zero => simp [fib_vals.2.1]
  | succ i ih =>
    have h1 : Nat.fib (i + 1 + 3) = Nat.fib (i + 2) + Nat.fib (i + 3) := by
      have heq : i + 1 + 3 = (i + 2) + 2 := by omega
      rw [heq, Nat.fib_add_two]
    have hpos : 0 < Nat.fib (i + 2) := fib_pos_of_pos (by omega)
    omega

private lemma f_eq_g (i : ℕ) : f i = g i := by
  unfold f
  apply s_getD_eq_g (i + 1) i
  rw [s_length]
  exact lt_fib_add_three i

private lemma f_eq_zero_iff (i : ℕ) :
    f i = 0 ↔ alpha ^ 2 < Int.fract ((i + 1 : ℝ) * alpha) := by
  rw [f_eq_g, g]
  split_ifs with h
  · constructor
    · intro h1; exact False.elim h1
    · intro h2; linarith
  · constructor
    · intro _
      exact lt_of_le_of_ne (not_lt.mp h) (fract_mul_alpha_ne_alpha_sq i).symm
    · intro _; rfl

private lemma f_eq_one_iff (i : ℕ) :
    f i = 1 ↔ Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 := by
  rw [f_eq_g, g]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma f_zero_or_one (i : ℕ) : f i = 0 ∨ f i = 1 := by
  rw [f_eq_g, g]
  split_ifs <;> simp

/-! ### 3. Reduction of `longest` and `a`, plus circle-step lemmas -/

private lemma a_eq_of_spec {d L i₀ : ℕ}
    (h_ex : mono d i₀ L)
    (h_max : ∀ i, ¬ mono d i (L + 1))
    (h_min : ∀ i < i₀, ¬ mono d i L) :
    a d = i₀ := by
  have hlong : longest d = L := by
    unfold longest
    apply IsGreatest.csSup_eq
    refine ⟨⟨i₀, h_ex⟩, ?_⟩
    rintro k ⟨i, hik⟩
    by_contra hgt
    push Not at hgt
    exact h_max i (fun j hj => hik j (by omega))
  unfold a
  rw [hlong]
  apply IsLeast.csInf_eq
  refine ⟨h_ex, ?_⟩
  intro i hi
  by_contra hlt
  push Not at hlt
  exact h_min i hlt hi

/-- Negative step `-ε` on `ℝ / ℤ` with `0 < ε ≤ α^2`: color-0 run characterization. -/
private lemma neg_step_zero_iff {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hε0 : 0 < ε) (hε : ε ≤ alpha ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    (∀ j < k, alpha ^ 2 < Int.fract (x - (j : ℝ) * ε)) ↔
      alpha ^ 2 + ((k - 1 : ℕ) : ℝ) * ε < x := by
  constructor
  · intro h
    have hstep : ∀ j < k, Int.fract (x - (j : ℝ) * ε) = x - (j : ℝ) * ε := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        exact Int.fract_eq_self.mpr ⟨hx0, hx1⟩
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hgt := h j (by omega)
        rw [hprev] at hgt
        have hlo : 0 ≤ x - ((j + 1 : ℕ) : ℝ) * ε := by
          push_cast; linarith
        have hhi : x - ((j + 1 : ℕ) : ℝ) * ε < 1 := by
          have : 0 ≤ ((j + 1 : ℕ) : ℝ) * ε := by positivity
          linarith
        exact Int.fract_eq_self.mpr ⟨hlo, hhi⟩
    have hlast := h (k - 1) (by omega)
    rw [hstep (k - 1) (by omega)] at hlast
    linarith
  · intro h j hj
    have hjle : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k - 1)
    have hmul : (j : ℝ) * ε ≤ ((k - 1 : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_right hjle hε0.le
    have hlo : alpha ^ 2 < x - (j : ℝ) * ε := by linarith
    have hhi : x - (j : ℝ) * ε < 1 := by
      have : 0 ≤ (j : ℝ) * ε := by positivity
      linarith
    have h0 : 0 ≤ x - (j : ℝ) * ε := by
      have : 0 < alpha ^ 2 := alpha_pow_pos 2
      linarith
    rw [Int.fract_eq_self.mpr ⟨h0, hhi⟩]
    exact hlo

/-- Negative step `-ε` on `ℝ / ℤ` with `0 < ε ≤ α^2`: color-1 upper bound. -/
private lemma neg_step_one_bound {x ε : ℝ} (hx0 : 0 ≤ x) (hx : x < alpha ^ 2)
    (hε0 : 0 < ε) (hε : ε ≤ alpha ^ 2) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ j < k, Int.fract (x - (j : ℝ) * ε) < alpha ^ 2) :
    ((k - 1 : ℕ) : ℝ) * ε < alpha ^ 2 := by
  have hstep : ∀ j < k, Int.fract (x - (j : ℝ) * ε) = x - (j : ℝ) * ε ∧
      0 ≤ x - (j : ℝ) * ε := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact ⟨Int.fract_eq_self.mpr ⟨hx0, by linarith [alpha_sq_lt_half]⟩, hx0⟩
    | succ j ih =>
      intro hj
      obtain ⟨_, hprev0⟩ := ih (by omega)
      have hge0 : 0 ≤ x - ((j + 1 : ℕ) : ℝ) * ε := by
        by_contra hlt
        push Not at hlt
        have hlo : 0 ≤ x - ((j + 1 : ℕ) : ℝ) * ε + 1 := by
          have : x - ((j + 1 : ℕ) : ℝ) * ε = (x - (j : ℝ) * ε) - ε := by push_cast; ring
          linarith [alpha_sq_lt_half]
        have hhi : x - ((j + 1 : ℕ) : ℝ) * ε + 1 < 1 := by linarith
        have hfr : Int.fract (x - ((j + 1 : ℕ) : ℝ) * ε) = x - ((j + 1 : ℕ) : ℝ) * ε + 1 := by
          have h1 : x - ((j + 1 : ℕ) : ℝ) * ε = (-1 : ℤ) + (x - ((j + 1 : ℕ) : ℝ) * ε + 1) := by
            push_cast; ring
          conv_lhs => rw [h1]
          rw [Int.fract_intCast_add]
          exact Int.fract_eq_self.mpr ⟨hlo, hhi⟩
        have hbad := h (j + 1) hj
        rw [hfr] at hbad
        have : x - ((j + 1 : ℕ) : ℝ) * ε = (x - (j : ℝ) * ε) - ε := by push_cast; ring
        have hα : alpha ^ 2 < alpha := by rw [alpha_sq]; linarith [alpha_gt_half]
        have hα2 : alpha ^ 2 + alpha = 1 := by linarith [alpha_sq]
        linarith
      have hlt1 : x - ((j + 1 : ℕ) : ℝ) * ε < 1 := by
        have : 0 ≤ ((j + 1 : ℕ) : ℝ) * ε := by positivity
        linarith [alpha_sq_lt_half]
      exact ⟨Int.fract_eq_self.mpr ⟨hge0, hlt1⟩, hge0⟩
  have hlast := (hstep (k - 1) (by omega)).2
  linarith

/-- Positive step `+ε` on `ℝ / ℤ` with `0 < ε < α^2`: color-0 run characterization. -/
private lemma pos_step_zero_iff {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hε0 : 0 < ε) (hε : ε < alpha ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    (∀ j < k, alpha ^ 2 < Int.fract (x + (j : ℝ) * ε)) ↔
      alpha ^ 2 < x ∧ x + ((k - 1 : ℕ) : ℝ) * ε < 1 := by
  constructor
  · intro h
    have h0 := h 0 (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩] at h0
    have hstep : ∀ j < k, Int.fract (x + (j : ℝ) * ε) = x + (j : ℝ) * ε ∧
        x + (j : ℝ) * ε < 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact ⟨Int.fract_eq_self.mpr ⟨hx0, hx1⟩, hx1⟩
      | succ j ih =>
        intro hj
        obtain ⟨_, hprev1⟩ := ih (by omega)
        have hlt1 : x + ((j + 1 : ℕ) : ℝ) * ε < 1 := by
          by_contra hge
          push Not at hge
          have hhi : x + ((j + 1 : ℕ) : ℝ) * ε - 1 < alpha ^ 2 := by
            have : x + ((j + 1 : ℕ) : ℝ) * ε = (x + (j : ℝ) * ε) + ε := by push_cast; ring
            linarith
          have hfr : Int.fract (x + ((j + 1 : ℕ) : ℝ) * ε) =
              x + ((j + 1 : ℕ) : ℝ) * ε - 1 := by
            have h1 : x + ((j + 1 : ℕ) : ℝ) * ε =
                (1 : ℤ) + (x + ((j + 1 : ℕ) : ℝ) * ε - 1) := by push_cast; ring
            conv_lhs => rw [h1]
            rw [Int.fract_intCast_add]
            exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [alpha_sq_lt_half]⟩
          have hbad := h (j + 1) hj
          rw [hfr] at hbad
          linarith
        have hge0 : 0 ≤ x + ((j + 1 : ℕ) : ℝ) * ε := by positivity
        exact ⟨Int.fract_eq_self.mpr ⟨hge0, hlt1⟩, hlt1⟩
    exact ⟨h0, (hstep (k - 1) (by omega)).2⟩
  · rintro ⟨hxlo, hxhi⟩ j hj
    have hjle : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k - 1)
    have hmul : (j : ℝ) * ε ≤ ((k - 1 : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_right hjle hε0.le
    have hlo : alpha ^ 2 < x + (j : ℝ) * ε := by
      have : 0 ≤ (j : ℝ) * ε := by positivity
      linarith
    have hhi : x + (j : ℝ) * ε < 1 := by linarith
    have h0 : 0 ≤ x + (j : ℝ) * ε := by positivity
    rw [Int.fract_eq_self.mpr ⟨h0, hhi⟩]
    exact hlo

/-- Positive step `+ε` on `ℝ / ℤ` with `0 < ε < α^2`: color-1 upper bound. -/
private lemma pos_step_one_bound {x ε : ℝ} (hx0 : 0 < x) (hx : x < alpha ^ 2)
    (hε0 : 0 < ε) (hε : ε < alpha ^ 2) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ j < k, Int.fract (x + (j : ℝ) * ε) < alpha ^ 2) :
    ((k - 1 : ℕ) : ℝ) * ε < alpha ^ 2 := by
  have hstep : ∀ j < k, Int.fract (x + (j : ℝ) * ε) = x + (j : ℝ) * ε ∧
      x + (j : ℝ) * ε < alpha ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨Int.fract_eq_self.mpr ⟨hx0.le, by linarith [alpha_sq_lt_half]⟩, hx⟩
    | succ j ih =>
      intro hj
      obtain ⟨_, hprev⟩ := ih (by omega)
      have hlt1 : x + ((j + 1 : ℕ) : ℝ) * ε < 1 := by
        have : x + ((j + 1 : ℕ) : ℝ) * ε = (x + (j : ℝ) * ε) + ε := by push_cast; ring
        linarith [alpha_sq_lt_half]
      have hge0 : 0 ≤ x + ((j + 1 : ℕ) : ℝ) * ε := by positivity
      have hfr : Int.fract (x + ((j + 1 : ℕ) : ℝ) * ε) = x + ((j + 1 : ℕ) : ℝ) * ε :=
        Int.fract_eq_self.mpr ⟨hge0, hlt1⟩
      have hbad := h (j + 1) hj
      rw [hfr] at hbad
      exact ⟨hfr, hbad⟩
  have hlast := (hstep (k - 1) (by omega)).2
  linarith

/-! ### 4. Minimality helper lemmas for the four families -/

private lemma min_1a (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i < Nat.fib (4 * n) - 1)
    (hgt : 1 - alpha ^ (4 * n - 1) < Int.fract ((i + 1 : ℝ) * alpha)) : False := by
  set m := i + 1
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m < Nat.fib (4 * n) := by omega
  set p : ℤ := ⌊(m : ℝ) * alpha⌋ + 1
  have hcast : (i : ℝ) + 1 = (m : ℝ) := by push_cast [m]; ring
  rw [hcast] at hgt
  have hpm_pos : 0 < (p : ℝ) - (m : ℝ) * alpha := by
    have : Int.fract ((m : ℝ) * alpha) < 1 := Int.fract_lt_one _
    simp only [p, Int.fract] at this ⊢
    push_cast; linarith
  have hpm_lt : (p : ℝ) - (m : ℝ) * alpha < alpha ^ (4 * n - 1) := by
    simp only [p, Int.fract] at hgt ⊢
    push_cast; linarith
  have hfib4m1 : (Nat.fib (4 * n - 1) : ℝ) * alpha - (Nat.fib (4 * n - 2) : ℝ) =
      alpha ^ (4 * n - 1) := by
    have h := fib_succ_mul_alpha (4 * n - 2)
    have hev : Even (4 * n - 2) := ⟨2 * n - 1, by omega⟩
    rw [hev.neg_one_pow] at h
    have hEq : 4 * n - 2 + 1 = 4 * n - 1 := by omega
    rw [hEq] at h
    linarith
  set D : ℤ := p * (Nat.fib (4 * n - 1) : ℤ) - (m : ℤ) * (Nat.fib (4 * n - 2) : ℤ)
  have hDR : (D : ℝ) = (Nat.fib (4 * n - 1) : ℝ) * ((p : ℝ) - (m : ℝ) * alpha) +
      (m : ℝ) * alpha ^ (4 * n - 1) := by
    rw [← hfib4m1]; push_cast [D]; ring
  have hFpos : (0 : ℝ) < (Nat.fib (4 * n - 1) : ℝ) := by
    exact_mod_cast fib_pos_of_pos (by omega)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    rw [hDR]
    have h1 := mul_pos hFpos hpm_pos
    have h2 := mul_pos (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < (m : ℝ))
      (alpha_pow_pos (4 * n - 1))
    linarith
  have hm_le : (m : ℝ) ≤ (Nat.fib (4 * n) : ℝ) := by exact_mod_cast hm_lt.le
  have hDlt : (D : ℝ) < (Nat.fib (4 * n + 1) : ℝ) * alpha ^ (4 * n - 1) := by
    rw [hDR]
    have h1 := mul_lt_mul_of_pos_left hpm_lt hFpos
    have h2 := mul_le_mul_of_nonneg_right hm_le (alpha_pow_pos (4 * n - 1)).le
    have hFsum : (Nat.fib (4 * n + 1) : ℝ) = (Nat.fib (4 * n - 1) : ℝ) + (Nat.fib (4 * n) : ℝ) := by
      have hEq : 4 * n + 1 = (4 * n - 1) + 2 := by omega
      have hEq2 : 4 * n = (4 * n - 1) + 1 := by omega
      rw [hEq, Nat.fib_add_two, ← hEq2]
      push_cast; ring
    rw [hFsum, add_mul]
    linarith
  have hD1 : D = 1 := int_eq_one_of_bounds hDpos (lt_trans hDlt (bound_1a n hn))
  have hc := fib_cassini (4 * n - 2)
  have hev : Even (4 * n - 2) := ⟨2 * n - 1, by omega⟩
  rw [hev.neg_one_pow] at hc
  have hEq1 : 4 * n - 2 + 1 = 4 * n - 1 := by omega
  have hEq2 : 4 * n - 2 + 2 = 4 * n := by omega
  rw [hEq1, hEq2] at hc
  have hrel : (p - (Nat.fib (4 * n - 1) : ℤ)) * (Nat.fib (4 * n - 1) : ℤ) =
      ((m : ℤ) - (Nat.fib (4 * n) : ℤ)) * (Nat.fib (4 * n - 2) : ℤ) := by
    linarith [hD1, hc]
  have hdvd : (Nat.fib (4 * n - 1) : ℤ) ∣ ((m : ℤ) - (Nat.fib (4 * n) : ℤ)) := by
    have h' : (p - (Nat.fib (4 * n - 1) : ℤ)) * (Nat.fib ((4 * n - 2) + 1) : ℤ) =
        ((m : ℤ) - (Nat.fib (4 * n) : ℤ)) * (Nat.fib (4 * n - 2) : ℤ) := by
      simpa [hEq1] using hrel
    simpa [hEq1] using fib_dvd_of_mul_eq h'
  obtain ⟨q, hq⟩ := hdvd
  have hF_sum : Nat.fib (4 * n) = Nat.fib (4 * n - 2) + Nat.fib (4 * n - 1) := by
    have h1 := Nat.fib_add_two (n := 4 * n - 2)
    rwa [hEq1, hEq2] at h1
  have hF_lt : Nat.fib (4 * n - 2) < Nat.fib (4 * n - 1) := by
    have := fib_lt_succ (k := 4 * n - 2) (by omega)
    rwa [hEq1] at this
  have hq_eq : q = -1 := by
    apply int_eq_neg_one_of_mul (b := (Nat.fib (4 * n - 1) : ℤ)) (c := (m : ℤ) - (Nat.fib (4 * n) : ℤ))
    · exact_mod_cast fib_pos_of_pos (by omega)
    · have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
      have : (Nat.fib (4 * n) : ℤ) = (Nat.fib (4 * n - 2) : ℤ) + (Nat.fib (4 * n - 1) : ℤ) := by
        exact_mod_cast hF_sum
      have : (Nat.fib (4 * n - 2) : ℤ) < (Nat.fib (4 * n - 1) : ℤ) := by exact_mod_cast hF_lt
      linarith
    · have : (m : ℤ) < (Nat.fib (4 * n) : ℤ) := by exact_mod_cast hm_lt
      linarith
    · exact hq
  have hm_eq : m = Nat.fib (4 * n - 2) := by
    have hsumZ : (Nat.fib (4 * n) : ℤ) = (Nat.fib (4 * n - 2) : ℤ) + (Nat.fib (4 * n - 1) : ℤ) := by
      exact_mod_cast hF_sum
    have : (m : ℤ) = (Nat.fib (4 * n - 2) : ℤ) := by rw [hq_eq] at hq; linarith
    exact_mod_cast this
  have hp_eq : p = (Nat.fib (4 * n - 3) : ℤ) := by
    have hFposZ : (Nat.fib (4 * n - 1) : ℤ) ≠ 0 := by
      exact_mod_cast (fib_pos_of_pos (by omega : 1 ≤ 4 * n - 1)).ne'
    have h1 : (p - (Nat.fib (4 * n - 1) : ℤ)) * (Nat.fib (4 * n - 1) : ℤ) =
        (-(Nat.fib (4 * n - 2) : ℤ)) * (Nat.fib (4 * n - 1) : ℤ) := by
      rw [hq, hq_eq] at hrel; linarith
    have h2 : p - (Nat.fib (4 * n - 1) : ℤ) = -(Nat.fib (4 * n - 2) : ℤ) :=
      mul_right_cancel₀ hFposZ h1
    have hFsum2 : Nat.fib (4 * n - 1) = Nat.fib (4 * n - 3) + Nat.fib (4 * n - 2) := by
      have h := Nat.fib_add_two (n := 4 * n - 3)
      have ha : 4 * n - 3 + 1 = 4 * n - 2 := by omega
      have hb : 4 * n - 3 + 2 = 4 * n - 1 := by omega
      rwa [ha, hb] at h
    have hsumZ2 : (Nat.fib (4 * n - 1) : ℤ) = (Nat.fib (4 * n - 3) : ℤ) + (Nat.fib (4 * n - 2) : ℤ) := by
      exact_mod_cast hFsum2
    linarith
  have hfib4m2 : (Nat.fib (4 * n - 3) : ℝ) - (Nat.fib (4 * n - 2) : ℝ) * alpha =
      alpha ^ (4 * n - 2) := by
    have h := fib_succ_mul_alpha (4 * n - 3)
    have hodd : Odd (4 * n - 3) := ⟨2 * n - 2, by omega⟩
    rw [hodd.neg_one_pow] at h
    have ha : 4 * n - 3 + 1 = 4 * n - 2 := by omega
    rw [ha] at h
    linarith
  rw [hm_eq, hp_eq] at hpm_lt
  push_cast at hpm_lt
  have hcontra : alpha ^ (4 * n - 1) < alpha ^ (4 * n - 2) :=
    alpha_pow_strictAnti (by omega)
  linarith

private lemma min_1b (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i < Nat.fib (2 * n + 3) - 2)
    (hlo : alpha ^ 2 < Int.fract ((i + 1 : ℝ) * alpha))
    (hhi : Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 + alpha ^ (2 * n + 1) - alpha ^ (4 * n + 1)) :
    False := by
  set m := i + 2
  have hm_lt : m < Nat.fib (2 * n + 3) := by omega
  set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋ + 1
  have hm_alpha : (m : ℝ) * alpha = ((i : ℝ) + 1) * alpha + alpha := by
    have h1 : (m : ℝ) = (i : ℝ) + 2 := by push_cast [m]; ring
    rw [h1]; ring
  have hma_pos : 0 < (m : ℝ) * alpha - (p : ℝ) := by
    simp only [p, Int.fract] at hlo ⊢
    push_cast
    rw [alpha_sq] at hlo
    linarith only [hlo, hm_alpha]
  have hma_lt_exact : (m : ℝ) * alpha - (p : ℝ) < alpha ^ (2 * n + 1) - alpha ^ (4 * n + 1) := by
    simp only [p, Int.fract] at hhi ⊢
    push_cast
    rw [alpha_sq] at hhi
    linarith only [hhi, hm_alpha]
  have hma_lt : (m : ℝ) * alpha - (p : ℝ) < alpha ^ (2 * n + 1) := by
    linarith [alpha_pow_pos (4 * n + 1)]
  have hfib : (Nat.fib (2 * n + 1) : ℝ) - (Nat.fib (2 * n + 2) : ℝ) * alpha =
      alpha ^ (2 * n + 2) := by
    have h := fib_succ_mul_alpha (2 * n + 1)
    have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
    rw [hodd.neg_one_pow] at h
    linarith
  set D : ℤ := (m : ℤ) * (Nat.fib (2 * n + 1) : ℤ) - p * (Nat.fib (2 * n + 2) : ℤ)
  have hDR : (D : ℝ) = (Nat.fib (2 * n + 2) : ℝ) * ((m : ℝ) * alpha - (p : ℝ)) +
      (m : ℝ) * alpha ^ (2 * n + 2) := by
    rw [← hfib]; push_cast [D]; ring
  have hFpos : (0 : ℝ) < (Nat.fib (2 * n + 2) : ℝ) := by
    exact_mod_cast fib_pos_of_pos (by omega)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    rw [hDR]
    have h1 := mul_pos hFpos hma_pos
    have h2 := mul_pos (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < (m : ℝ))
      (alpha_pow_pos (2 * n + 2))
    linarith
  have hm_le : (m : ℝ) ≤ (Nat.fib (2 * n + 3) : ℝ) := by exact_mod_cast hm_lt.le
  have hDlt : (D : ℝ) < (Nat.fib (2 * n + 2) : ℝ) * alpha ^ (2 * n + 1) +
      (Nat.fib (2 * n + 3) : ℝ) * alpha ^ (2 * n + 2) := by
    rw [hDR]
    have h1 := mul_lt_mul_of_pos_left hma_lt hFpos
    have h2 := mul_le_mul_of_nonneg_right hm_le (alpha_pow_pos (2 * n + 2)).le
    linarith
  have hD1 : D = 1 := int_eq_one_of_bounds hDpos (lt_trans hDlt (bound_1b n hn))
  have hc := fib_cassini (2 * n)
  have hev : Even (2 * n) := ⟨n, by omega⟩
  rw [hev.neg_one_pow] at hc
  have hrel : (p - (Nat.fib (2 * n) : ℤ)) * (Nat.fib (2 * n + 2) : ℤ) =
      ((m : ℤ) - (Nat.fib (2 * n + 1) : ℤ)) * (Nat.fib (2 * n + 1) : ℤ) := by
    linarith [hD1, hc]
  have hdvd : (Nat.fib (2 * n + 2) : ℤ) ∣ ((m : ℤ) - (Nat.fib (2 * n + 1) : ℤ)) :=
    fib_dvd_of_mul_eq (k := 2 * n + 1) hrel
  obtain ⟨q, hq⟩ := hdvd
  have hF_sum : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) :=
    Nat.fib_add_two
  have hF_lt : Nat.fib (2 * n + 1) < Nat.fib (2 * n + 2) := fib_lt_succ (by omega)
  have hq_eq : q = 0 := by
    apply int_eq_zero_of_mul (b := (Nat.fib (2 * n + 2) : ℤ)) (c := (m : ℤ) - (Nat.fib (2 * n + 1) : ℤ))
    · exact_mod_cast fib_pos_of_pos (by omega)
    · have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 1 ≤ m)
      have : (Nat.fib (2 * n + 1) : ℤ) < (Nat.fib (2 * n + 2) : ℤ) := by exact_mod_cast hF_lt
      linarith
    · have : (m : ℤ) < (Nat.fib (2 * n + 3) : ℤ) := by exact_mod_cast hm_lt
      have : (Nat.fib (2 * n + 3) : ℤ) =
          (Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n + 2) : ℤ) := by exact_mod_cast hF_sum
      linarith
    · exact hq
  have hm_eq : m = Nat.fib (2 * n + 1) := by
    have : (m : ℤ) = (Nat.fib (2 * n + 1) : ℤ) := by rw [hq_eq] at hq; linarith
    exact_mod_cast this
  have hp_eq : p = (Nat.fib (2 * n) : ℤ) := by
    have hFposZ : (Nat.fib (2 * n + 2) : ℤ) ≠ 0 := by
      exact_mod_cast (fib_pos_of_pos (by omega : 1 ≤ 2 * n + 2)).ne'
    have h1 : (p - (Nat.fib (2 * n) : ℤ)) * (Nat.fib (2 * n + 2) : ℤ) = 0 := by
      rw [hq, hq_eq] at hrel; linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact False.elim (hFposZ h2)
  have hfib_d : (Nat.fib (2 * n + 1) : ℝ) * alpha - (Nat.fib (2 * n) : ℝ) = alpha ^ (2 * n + 1) := by
    have h := fib_succ_mul_alpha (2 * n)
    rw [hev.neg_one_pow] at h
    linarith
  rw [hm_eq, hp_eq] at hma_lt_exact
  push_cast at hma_lt_exact
  have hpos : 0 < alpha ^ (4 * n + 1) := alpha_pow_pos _
  linarith

private lemma min_2a (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i < Nat.fib (6 * n + 3) / 2 - 1)
    (hlo : 1 / 2 - alpha ^ (12 * n - 3) / 2 < Int.fract ((i + 1 : ℝ) * alpha))
    (hhi : Int.fract ((i + 1 : ℝ) * alpha) < 1 / 2 + alpha ^ (6 * n) / 2) : False := by
  set m := i + 1
  set M := 2 * m
  have hF3_even : 2 ∣ Nat.fib (6 * n + 3) := by
    have hEq : 6 * n + 3 = 3 * (2 * n + 1) := by omega
    rw [hEq]; exact fib_mul_three_even (2 * n + 1)
  have hM_lt : M < Nat.fib (6 * n + 3) := by
    obtain ⟨t, ht⟩ := hF3_even
    omega
  set q : ℤ := ⌊(m : ℝ) * alpha⌋
  set r : ℤ := 2 * q + 1
  have hcast : (i : ℝ) + 1 = (m : ℝ) := by push_cast [m]; ring
  rw [hcast] at hlo hhi
  have hMR : (M : ℝ) * alpha = 2 * ((m : ℝ) * alpha) := by push_cast [M]; ring
  have hMr_lo : -(alpha ^ (12 * n - 3)) < (M : ℝ) * alpha - (r : ℝ) := by
    simp only [r, q, Int.fract] at hlo ⊢
    push_cast
    linarith only [hlo, hMR]
  have hMr_hi : (M : ℝ) * alpha - (r : ℝ) < alpha ^ (6 * n) := by
    simp only [r, q, Int.fract] at hhi ⊢
    push_cast
    linarith only [hhi, hMR]
  have hne : (M : ℝ) * alpha ≠ (r : ℝ) := by
    simpa using alpha_irrational r (M : ℤ) (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow_le : alpha ^ (12 * n - 3) ≤ alpha ^ (6 * n + 3) := alpha_pow_anti (by omega)
    have hodd : Odd (6 * n + 3) := ⟨3 * n + 1, by omega⟩
    exact no_upper_approx (6 * n + 3) (by omega) hodd M (by omega) hM_lt.le r
      ⟨by linarith, by linarith⟩
  · have hfib : (Nat.fib (6 * n + 1) : ℝ) - (Nat.fib (6 * n + 2) : ℝ) * alpha =
        alpha ^ (6 * n + 2) := by
      have h := fib_succ_mul_alpha (6 * n + 1)
      have hodd : Odd (6 * n + 1) := ⟨3 * n, by omega⟩
      rw [hodd.neg_one_pow] at h
      linarith
    set D : ℤ := (M : ℤ) * (Nat.fib (6 * n + 1) : ℤ) - r * (Nat.fib (6 * n + 2) : ℤ)
    have hDR : (D : ℝ) = (Nat.fib (6 * n + 2) : ℝ) * ((M : ℝ) * alpha - (r : ℝ)) +
        (M : ℝ) * alpha ^ (6 * n + 2) := by
      rw [← hfib]; push_cast [D]; ring
    have hFpos : (0 : ℝ) < (Nat.fib (6 * n + 2) : ℝ) := by
      exact_mod_cast fib_pos_of_pos (by omega)
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      rw [hDR]
      have h1 := mul_pos hFpos (by linarith : 0 < (M : ℝ) * alpha - (r : ℝ))
      have h2 := mul_pos (by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < (M : ℝ))
        (alpha_pow_pos (6 * n + 2))
      linarith
    have hM_le : (M : ℝ) ≤ (Nat.fib (6 * n + 3) : ℝ) := by exact_mod_cast hM_lt.le
    have hDlt : (D : ℝ) < (Nat.fib (6 * n + 2) : ℝ) * alpha ^ (6 * n) +
        (Nat.fib (6 * n + 3) : ℝ) * alpha ^ (6 * n + 2) := by
      rw [hDR]
      have h1 := mul_lt_mul_of_pos_left hMr_hi hFpos
      have h2 := mul_le_mul_of_nonneg_right hM_le (alpha_pow_pos (6 * n + 2)).le
      linarith
    have hD1 : D = 1 := int_eq_one_of_bounds hDpos (lt_trans hDlt (bound_2a n hn))
    have hc := fib_cassini (6 * n)
    have hev : Even (6 * n) := ⟨3 * n, by omega⟩
    rw [hev.neg_one_pow] at hc
    have hrel : (r - (Nat.fib (6 * n) : ℤ)) * (Nat.fib (6 * n + 2) : ℤ) =
        ((M : ℤ) - (Nat.fib (6 * n + 1) : ℤ)) * (Nat.fib (6 * n + 1) : ℤ) := by
      linarith [hD1, hc]
    have hdvd : (Nat.fib (6 * n + 2) : ℤ) ∣ ((M : ℤ) - (Nat.fib (6 * n + 1) : ℤ)) :=
      fib_dvd_of_mul_eq (k := 6 * n + 1) hrel
    obtain ⟨k0, hk0⟩ := hdvd
    have hF_sum : Nat.fib (6 * n + 3) = Nat.fib (6 * n + 1) + Nat.fib (6 * n + 2) :=
      Nat.fib_add_two
    have hF_lt : Nat.fib (6 * n + 1) < Nat.fib (6 * n + 2) := fib_lt_succ (by omega)
    have hk0_eq : k0 = 0 := by
      apply int_eq_zero_of_mul (b := (Nat.fib (6 * n + 2) : ℤ))
        (c := (M : ℤ) - (Nat.fib (6 * n + 1) : ℤ))
      · exact_mod_cast fib_pos_of_pos (by omega)
      · have : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (by omega : 1 ≤ M)
        have : (Nat.fib (6 * n + 1) : ℤ) < (Nat.fib (6 * n + 2) : ℤ) := by exact_mod_cast hF_lt
        linarith
      · have : (M : ℤ) < (Nat.fib (6 * n + 3) : ℤ) := by exact_mod_cast hM_lt
        have : (Nat.fib (6 * n + 3) : ℤ) =
            (Nat.fib (6 * n + 1) : ℤ) + (Nat.fib (6 * n + 2) : ℤ) := by exact_mod_cast hF_sum
        linarith
      · exact hk0
    have hM_eq : M = Nat.fib (6 * n + 1) := by
      have : (M : ℤ) = (Nat.fib (6 * n + 1) : ℤ) := by rw [hk0_eq] at hk0; linarith
      exact_mod_cast this
    have hodd : Nat.fib (6 * n + 1) % 2 = 1 := by
      have hEq : 6 * n + 1 = 3 * (2 * n) + 1 := by omega
      rw [hEq]; exact fib_mul_three_add_one_odd (2 * n)
    omega

private lemma min_2b (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i < Nat.fib (6 * n) / 2 - 2)
    (hlo : 1 / 2 + alpha ^ 2 - alpha ^ (6 * n - 3) / 2 < Int.fract ((i + 1 : ℝ) * alpha))
    (hhi : Int.fract ((i + 1 : ℝ) * alpha) < 1 / 2 + alpha ^ 2 - alpha ^ (12 * n - 9) / 2) :
    False := by
  set m := i + 2
  set M := 2 * m
  have hF6_even : 2 ∣ Nat.fib (6 * n) := by
    have hEq : 6 * n = 3 * (2 * n) := by omega
    rw [hEq]; exact fib_mul_three_even (2 * n)
  have hM_lt : M < Nat.fib (6 * n) := by
    obtain ⟨t, ht⟩ := hF6_even
    omega
  set q : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
  set r : ℤ := 2 * q + 3
  have hMR : (M : ℝ) * alpha = 2 * (((i : ℝ) + 1) * alpha) + 2 * alpha := by
    push_cast [M, m]; ring
  have hrM_pos : 0 < (r : ℝ) - (M : ℝ) * alpha := by
    simp only [r, q, Int.fract] at hhi ⊢
    push_cast
    rw [alpha_sq] at hhi
    have hpos : 0 < alpha ^ (12 * n - 9) := alpha_pow_pos _
    linarith only [hhi, hMR, hpos]
  have hrM_lt : (r : ℝ) - (M : ℝ) * alpha < alpha ^ (6 * n - 3) := by
    simp only [r, q, Int.fract] at hlo ⊢
    push_cast
    rw [alpha_sq] at hlo
    linarith only [hlo, hMR]
  have hfib : (Nat.fib (6 * n - 1) : ℝ) * alpha - (Nat.fib (6 * n - 2) : ℝ) =
      alpha ^ (6 * n - 1) := by
    have h := fib_succ_mul_alpha (6 * n - 2)
    have hev : Even (6 * n - 2) := ⟨3 * n - 1, by omega⟩
    rw [hev.neg_one_pow] at h
    have hEq : 6 * n - 2 + 1 = 6 * n - 1 := by omega
    rw [hEq] at h
    linarith
  set D : ℤ := r * (Nat.fib (6 * n - 1) : ℤ) - (M : ℤ) * (Nat.fib (6 * n - 2) : ℤ)
  have hDR : (D : ℝ) = (Nat.fib (6 * n - 1) : ℝ) * ((r : ℝ) - (M : ℝ) * alpha) +
      (M : ℝ) * alpha ^ (6 * n - 1) := by
    rw [← hfib]; push_cast [D]; ring
  have hFpos : (0 : ℝ) < (Nat.fib (6 * n - 1) : ℝ) := by
    exact_mod_cast fib_pos_of_pos (by omega)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    rw [hDR]
    have h1 := mul_pos hFpos hrM_pos
    have h2 := mul_pos (by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < (M : ℝ))
      (alpha_pow_pos (6 * n - 1))
    linarith
  have hM_le : (M : ℝ) ≤ (Nat.fib (6 * n) : ℝ) := by exact_mod_cast hM_lt.le
  have hDlt : (D : ℝ) < (Nat.fib (6 * n - 1) : ℝ) * alpha ^ (6 * n - 3) +
      (Nat.fib (6 * n) : ℝ) * alpha ^ (6 * n - 1) := by
    rw [hDR]
    have h1 := mul_lt_mul_of_pos_left hrM_lt hFpos
    have h2 := mul_le_mul_of_nonneg_right hM_le (alpha_pow_pos (6 * n - 1)).le
    linarith
  have hD1 : D = 1 := int_eq_one_of_bounds hDpos (lt_trans hDlt (bound_2b n hn))
  have hc := fib_cassini (6 * n - 2)
  have hev : Even (6 * n - 2) := ⟨3 * n - 1, by omega⟩
  rw [hev.neg_one_pow] at hc
  have hEq1 : 6 * n - 2 + 1 = 6 * n - 1 := by omega
  have hEq2 : 6 * n - 2 + 2 = 6 * n := by omega
  rw [hEq1, hEq2] at hc
  have hrel : (r - (Nat.fib (6 * n - 1) : ℤ)) * (Nat.fib (6 * n - 1) : ℤ) =
      ((M : ℤ) - (Nat.fib (6 * n) : ℤ)) * (Nat.fib (6 * n - 2) : ℤ) := by
    linarith [hD1, hc]
  have hdvd : (Nat.fib (6 * n - 1) : ℤ) ∣ ((M : ℤ) - (Nat.fib (6 * n) : ℤ)) := by
    have h' : (r - (Nat.fib (6 * n - 1) : ℤ)) * (Nat.fib ((6 * n - 2) + 1) : ℤ) =
        ((M : ℤ) - (Nat.fib (6 * n) : ℤ)) * (Nat.fib (6 * n - 2) : ℤ) := by
      simpa [hEq1] using hrel
    simpa [hEq1] using fib_dvd_of_mul_eq h'
  obtain ⟨k0, hk0⟩ := hdvd
  have hF_sum : Nat.fib (6 * n) = Nat.fib (6 * n - 2) + Nat.fib (6 * n - 1) := by
    have h1 := Nat.fib_add_two (n := 6 * n - 2)
    rwa [hEq1, hEq2] at h1
  have hF_lt : Nat.fib (6 * n - 2) < Nat.fib (6 * n - 1) := by
    have := fib_lt_succ (k := 6 * n - 2) (by omega)
    rwa [hEq1] at this
  have hk0_eq : k0 = -1 := by
    apply int_eq_neg_one_of_mul (b := (Nat.fib (6 * n - 1) : ℤ)) (c := (M : ℤ) - (Nat.fib (6 * n) : ℤ))
    · exact_mod_cast fib_pos_of_pos (by omega)
    · have : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (by omega : 1 ≤ M)
      have : (Nat.fib (6 * n) : ℤ) =
          (Nat.fib (6 * n - 2) : ℤ) + (Nat.fib (6 * n - 1) : ℤ) := by exact_mod_cast hF_sum
      have : (Nat.fib (6 * n - 2) : ℤ) < (Nat.fib (6 * n - 1) : ℤ) := by exact_mod_cast hF_lt
      linarith
    · have : (M : ℤ) < (Nat.fib (6 * n) : ℤ) := by exact_mod_cast hM_lt
      linarith
    · exact hk0
  have hM_eq : M = Nat.fib (6 * n - 2) := by
    have hsumZ : (Nat.fib (6 * n) : ℤ) =
        (Nat.fib (6 * n - 2) : ℤ) + (Nat.fib (6 * n - 1) : ℤ) := by exact_mod_cast hF_sum
    have : (M : ℤ) = (Nat.fib (6 * n - 2) : ℤ) := by rw [hk0_eq] at hk0; linarith
    exact_mod_cast this
  have hodd : Nat.fib (6 * n - 2) % 2 = 1 := by
    have hEq : 6 * n - 2 = 3 * (2 * n - 1) + 1 := by omega
    rw [hEq]; exact fib_mul_three_add_one_odd (2 * n - 1)
  omega

/-! ### 5. The four identities -/

private lemma case_1a (n : ℕ) (hn : 0 < n) :
    a (Nat.fib (2 * n)) = Nat.fib (4 * n) - 1 := by
  set d := Nat.fib (2 * n)
  set L := lucas (2 * n - 1) + 1
  set i₀ := Nat.fib (4 * n) - 1
  set ε := alpha ^ (2 * n)
  have hε0 : 0 < ε := alpha_pow_pos _
  have hεle : ε ≤ alpha ^ 2 := alpha_pow_anti (by omega)
  have hfib_d : (d : ℝ) * alpha = (Nat.fib (2 * n - 1) : ℝ) - ε := by
    have h := fib_succ_mul_alpha (2 * n - 1)
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [hodd.neg_one_pow] at h
    have hEq : 2 * n - 1 + 1 = 2 * n := by omega
    rw [hEq] at h
    linarith
  have hfract_step : ∀ i j : ℕ,
      Int.fract (((i + j * d : ℕ) + 1 : ℝ) * alpha) =
        Int.fract (Int.fract ((i + 1 : ℝ) * alpha) - (j : ℝ) * ε) := by
    intro i j
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
    have hx : (i + 1 : ℝ) * alpha = (p : ℝ) + x := by simp only [p, x, Int.fract]; ring
    have h1 : (((i + j * d : ℕ) + 1 : ℝ) * alpha) =
        ((p + (j : ℤ) * (Nat.fib (2 * n - 1) : ℤ) : ℤ) : ℝ) + (x - (j : ℝ) * ε) := by
      push_cast
      calc (((i : ℝ) + (j : ℝ) * (d : ℝ)) + 1) * alpha
          = ((i : ℝ) + 1) * alpha + (j : ℝ) * ((d : ℝ) * alpha) := by ring
        _ = ((p : ℝ) + x) + (j : ℝ) * ((Nat.fib (2 * n - 1) : ℝ) - ε) := by rw [hx, hfib_d]
        _ = ((p : ℝ) + (j : ℝ) * (Nat.fib (2 * n - 1) : ℝ)) + (x - (j : ℝ) * ε) := by ring
    rw [h1, Int.fract_intCast_add]
  have hluc_eq : (lucas (2 * n - 1) : ℝ) * ε = alpha - alpha ^ (4 * n - 1) := by
    have hb := lucas_binet (2 * n - 1)
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    have hneg : (-alpha) ^ (2 * n - 1) = -(alpha ^ (2 * n - 1)) := by
      rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow]; ring
    rw [hneg] at hb
    have hpow : alpha ^ (2 * n) = alpha ^ (2 * n - 1) * alpha := by
      rw [← pow_succ]; congr 1; omega
    have h1 : phi ^ (2 * n - 1) * alpha ^ (2 * n) = alpha := by
      rw [hpow]
      calc phi ^ (2 * n - 1) * (alpha ^ (2 * n - 1) * alpha)
          = (phi ^ (2 * n - 1) * alpha ^ (2 * n - 1)) * alpha := by ring
        _ = alpha := by rw [phi_pow_mul_alpha_pow, one_mul]
    have h2 : alpha ^ (2 * n - 1) * alpha ^ (2 * n) = alpha ^ (4 * n - 1) := by
      rw [← pow_add]; congr 1; omega
    calc (lucas (2 * n - 1) : ℝ) * ε
        = (phi ^ (2 * n - 1) + -(alpha ^ (2 * n - 1))) * alpha ^ (2 * n) := by rw [hb]
      _ = phi ^ (2 * n - 1) * alpha ^ (2 * n) - alpha ^ (2 * n - 1) * alpha ^ (2 * n) := by ring
      _ = alpha - alpha ^ (4 * n - 1) := by rw [h1, h2]
  have hmono_zero_iff : ∀ (i k : ℕ), 1 ≤ k → f i = 0 →
      (mono d i k ↔ alpha ^ 2 + ((k - 1 : ℕ) : ℝ) * ε < Int.fract ((i + 1 : ℝ) * alpha)) := by
    intro i k hk hfi
    unfold mono
    simp only [hfi]
    have hiff : (∀ j < k, f (i + j * d) = 0) ↔
        ∀ j < k, alpha ^ 2 < Int.fract (Int.fract ((i + 1 : ℝ) * alpha) - (j : ℝ) * ε) := by
      constructor <;> intro h j hj
      · rw [← hfract_step i j]; exact (f_eq_zero_iff _).mp (h j hj)
      · exact (f_eq_zero_iff _).mpr (by rw [hfract_step i j]; exact h j hj)
    rw [hiff]
    exact neg_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) hε0 hεle hk
  have hnot_one_L : ∀ i, f i = 1 → ¬ mono d i L := by
    intro i hfi hmono
    have hlt : Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 := (f_eq_one_iff i).mp hfi
    have hall : ∀ j < L, Int.fract (Int.fract ((i + 1 : ℝ) * alpha) - (j : ℝ) * ε) < alpha ^ 2 := by
      intro j hj
      rw [← hfract_step i j]
      exact (f_eq_one_iff _).mp (by rw [hmono j hj, hfi])
    have hbd := neg_step_one_bound (Int.fract_nonneg _) hlt hε0 hεle (by omega) hall
    have hLm1 : L - 1 = lucas (2 * n - 1) := by omega
    rw [hLm1, hluc_eq] at hbd
    have hle : alpha ^ (4 * n - 1) ≤ alpha ^ 3 := alpha_pow_anti (by omega)
    have h3 : alpha - alpha ^ 3 = alpha ^ 2 := by linarith [alpha_cube, alpha_sq]
    linarith
  have hmono_L_iff : ∀ i, mono d i L ↔ 1 - alpha ^ (4 * n - 1) < Int.fract ((i + 1 : ℝ) * alpha) := by
    intro i
    constructor
    · intro hmono
      rcases f_zero_or_one i with h0 | h1
      · have h := (hmono_zero_iff i L (by omega) h0).mp hmono
        have hLm1 : L - 1 = lucas (2 * n - 1) := by omega
        rw [hLm1, hluc_eq, alpha_sq] at h
        linarith
      · exact False.elim (hnot_one_L i h1 hmono)
    · intro hgt
      have h0 : f i = 0 := by
        rw [f_eq_zero_iff, alpha_sq]
        have : alpha ^ (4 * n - 1) < alpha := by
          simpa using alpha_pow_strictAnti (show 1 < 4 * n - 1 by omega)
        linarith
      rw [hmono_zero_iff i L (by omega) h0]
      have hLm1 : L - 1 = lucas (2 * n - 1) := by omega
      rw [hLm1, hluc_eq, alpha_sq]
      linarith
  apply a_eq_of_spec (L := L)
  · rw [hmono_L_iff]
    have hF4n_ge : 1 ≤ Nat.fib (4 * n) := fib_pos_of_pos (by omega)
    have hEq : ((i₀ : ℝ) + 1) = (Nat.fib (4 * n) : ℝ) := by
      have : i₀ + 1 = Nat.fib (4 * n) := by omega
      exact_mod_cast this
    rw [hEq]
    have hfib4 := fib_succ_mul_alpha (4 * n - 1)
    have hodd : Odd (4 * n - 1) := ⟨2 * n - 1, by omega⟩
    rw [hodd.neg_one_pow] at hfib4
    have h4Eq : 4 * n - 1 + 1 = 4 * n := by omega
    rw [h4Eq] at hfib4
    have hfr : Int.fract ((Nat.fib (4 * n) : ℝ) * alpha) = 1 - alpha ^ (4 * n) := by
      have h1 : (Nat.fib (4 * n) : ℝ) * alpha =
          (((Nat.fib (4 * n - 1) : ℤ) - 1 : ℤ) : ℝ) + (1 - alpha ^ (4 * n)) := by
        push_cast; linarith
      rw [h1, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith [alpha_pow_lt_one (k := 4 * n) (by omega)],
        by linarith [alpha_pow_pos (4 * n)]⟩
    rw [hfr]
    linarith [alpha_pow_strictAnti (show 4 * n - 1 < 4 * n by omega)]
  · intro i hmono
    rcases f_zero_or_one i with h0 | h1
    · have h := (hmono_zero_iff i (L + 1) (by omega) h0).mp hmono
      have hL : (L + 1 - 1 : ℕ) = lucas (2 * n - 1) + 1 := by omega
      rw [hL] at h
      push_cast at h
      have hlt1 : Int.fract ((i + 1 : ℝ) * alpha) < 1 := Int.fract_lt_one _
      have hpow : alpha ^ (4 * n - 1) < ε := alpha_pow_strictAnti (by omega)
      rw [add_mul, one_mul, hluc_eq, alpha_sq] at h
      linarith
    · exact hnot_one_L i h1 (fun j hj => hmono j (by omega))
  · intro i hi hmono
    exact min_1a n hn i hi ((hmono_L_iff i).mp hmono)

private lemma case_1b (n : ℕ) (hn : 0 < n) :
    a (Nat.fib (2 * n + 1)) = Nat.fib (2 * n + 3) - 2 := by
  set d := Nat.fib (2 * n + 1)
  set L := lucas (2 * n)
  set i₀ := Nat.fib (2 * n + 3) - 2
  set ε := alpha ^ (2 * n + 1)
  have hε0 : 0 < ε := alpha_pow_pos _
  have hεlt : ε < alpha ^ 2 := alpha_pow_strictAnti (by omega)
  have hL_ge2 : 2 ≤ L := by
    cases n with
    | zero => omega
    | succ k =>
      have : lucas (2 * (k + 1)) = lucas (2 * k + 1) + lucas (2 * k) := rfl
      have h1 := lucas_pos (2 * k + 1)
      have h2 := lucas_pos (2 * k)
      change 2 ≤ lucas (2 * (k + 1))
      omega
  have hfib_d : (d : ℝ) * alpha = (Nat.fib (2 * n) : ℝ) + ε := by
    have h := fib_succ_mul_alpha (2 * n)
    have hev : Even (2 * n) := ⟨n, by omega⟩
    rw [hev.neg_one_pow] at h
    linarith
  have hfract_step : ∀ i j : ℕ,
      Int.fract (((i + j * d : ℕ) + 1 : ℝ) * alpha) =
        Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (j : ℝ) * ε) := by
    intro i j
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
    have hx : (i + 1 : ℝ) * alpha = (p : ℝ) + x := by simp only [p, x, Int.fract]; ring
    have h1 : (((i + j * d : ℕ) + 1 : ℝ) * alpha) =
        ((p + (j : ℤ) * (Nat.fib (2 * n) : ℤ) : ℤ) : ℝ) + (x + (j : ℝ) * ε) := by
      push_cast
      calc (((i : ℝ) + (j : ℝ) * (d : ℝ)) + 1) * alpha
          = ((i : ℝ) + 1) * alpha + (j : ℝ) * ((d : ℝ) * alpha) := by ring
        _ = ((p : ℝ) + x) + (j : ℝ) * ((Nat.fib (2 * n) : ℝ) + ε) := by rw [hx, hfib_d]
        _ = ((p : ℝ) + (j : ℝ) * (Nat.fib (2 * n) : ℝ)) + (x + (j : ℝ) * ε) := by ring
    rw [h1, Int.fract_intCast_add]
  have hluc_eq : (L : ℝ) * ε = alpha + alpha ^ (4 * n + 1) := by
    have hb := lucas_binet (2 * n)
    have hev : Even (2 * n) := ⟨n, by omega⟩
    have hpos1 : (-alpha) ^ (2 * n) = alpha ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow]; ring
    rw [hpos1] at hb
    calc (L : ℝ) * ε
        = (phi ^ (2 * n) + alpha ^ (2 * n)) * alpha ^ (2 * n + 1) := by rw [hb]
      _ = (phi ^ (2 * n) * alpha ^ (2 * n)) * alpha + alpha ^ (2 * n) * alpha ^ (2 * n + 1) := by
          rw [pow_succ]; ring
      _ = alpha + alpha ^ (4 * n + 1) := by
          rw [phi_pow_mul_alpha_pow, one_mul, ← pow_add]
          congr 2; omega
  have hLm1_eq : ((L - 1 : ℕ) : ℝ) * ε = alpha - alpha ^ (2 * n + 1) + alpha ^ (4 * n + 1) := by
    have h1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1]; linarith [hluc_eq]
  have hmono_zero_iff : ∀ (i k : ℕ), 1 ≤ k → f i = 0 →
      (mono d i k ↔ alpha ^ 2 < Int.fract ((i + 1 : ℝ) * alpha) ∧
        Int.fract ((i + 1 : ℝ) * alpha) + ((k - 1 : ℕ) : ℝ) * ε < 1) := by
    intro i k hk hfi
    unfold mono
    simp only [hfi]
    have hiff : (∀ j < k, f (i + j * d) = 0) ↔
        ∀ j < k, alpha ^ 2 < Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (j : ℝ) * ε) := by
      constructor <;> intro h j hj
      · rw [← hfract_step i j]; exact (f_eq_zero_iff _).mp (h j hj)
      · exact (f_eq_zero_iff _).mpr (by rw [hfract_step i j]; exact h j hj)
    rw [hiff]
    exact pos_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) hε0 hεlt hk
  have hnot_one_L : ∀ i, f i = 1 → ¬ mono d i L := by
    intro i hfi hmono
    have hlt : Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 := (f_eq_one_iff i).mp hfi
    have hall : ∀ j < L, Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (j : ℝ) * ε) < alpha ^ 2 := by
      intro j hj
      rw [← hfract_step i j]
      exact (f_eq_one_iff _).mp (by rw [hmono j hj, hfi])
    have hxpos : 0 < Int.fract ((i + 1 : ℝ) * alpha) := by
      simpa using fract_mul_alpha_pos (r := i + 1) (by omega)
    have hbd := pos_step_one_bound hxpos hlt hε0 hεlt (by omega) hall
    rw [hLm1_eq] at hbd
    have hle : alpha ^ (2 * n + 1) ≤ alpha ^ 3 := alpha_pow_anti (by omega)
    have h3 : alpha - alpha ^ 3 = alpha ^ 2 := by linarith [alpha_cube, alpha_sq]
    have hpos : 0 < alpha ^ (4 * n + 1) := alpha_pow_pos _
    linarith
  have hmono_L_iff : ∀ i, mono d i L ↔
      alpha ^ 2 < Int.fract ((i + 1 : ℝ) * alpha) ∧
        Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 + alpha ^ (2 * n + 1) - alpha ^ (4 * n + 1) := by
    intro i
    constructor
    · intro hmono
      rcases f_zero_or_one i with h0 | h1
      · have ⟨hlo, hhi⟩ := (hmono_zero_iff i L (by omega) h0).mp hmono
        rw [hLm1_eq] at hhi
        exact ⟨hlo, by linarith [alpha_sq]⟩
      · exact False.elim (hnot_one_L i h1 hmono)
    · rintro ⟨hlo, hhi⟩
      have h0 : f i = 0 := (f_eq_zero_iff i).mpr hlo
      rw [hmono_zero_iff i L (by omega) h0, hLm1_eq]
      exact ⟨hlo, by linarith [alpha_sq]⟩
  apply a_eq_of_spec (L := L)
  · rw [hmono_L_iff]
    have hF_ge : 5 ≤ Nat.fib (2 * n + 3) := by
      calc 5 = Nat.fib 5 := fib_vals.2.2.2.1.symm
        _ ≤ Nat.fib (2 * n + 3) := Nat.fib_mono (by omega)
    have hEq : ((i₀ : ℝ) + 1) = (Nat.fib (2 * n + 3) : ℝ) - 1 := by
      have : i₀ + 2 = Nat.fib (2 * n + 3) := by omega
      have h1 : ((i₀ : ℝ) + 2) = (Nat.fib (2 * n + 3) : ℝ) := by exact_mod_cast this
      linarith
    rw [hEq]
    have hfib := fib_succ_mul_alpha (2 * n + 2)
    have hev : Even (2 * n + 2) := ⟨n + 1, by omega⟩
    rw [hev.neg_one_pow] at hfib
    have hfr : Int.fract (((Nat.fib (2 * n + 3) : ℝ) - 1) * alpha) =
        alpha ^ 2 + alpha ^ (2 * n + 3) := by
      have h1 : ((Nat.fib (2 * n + 3) : ℝ) - 1) * alpha =
          (((Nat.fib (2 * n + 2) : ℤ) - 1 : ℤ) : ℝ) + (alpha ^ 2 + alpha ^ (2 * n + 3)) := by
        push_cast; linarith [alpha_sq]
      rw [h1, Int.fract_intCast_add]
      have hlt : alpha ^ (2 * n + 3) < alpha := by
        simpa using alpha_pow_strictAnti (show 1 < 2 * n + 3 by omega)
      have hp1 : 0 < alpha ^ 2 := alpha_pow_pos 2
      have hp2 : 0 < alpha ^ (2 * n + 3) := alpha_pow_pos _
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [alpha_sq]⟩
    rw [hfr]
    constructor
    · linarith [alpha_pow_pos (2 * n + 3)]
    · have hdiff : alpha ^ (2 * n + 1) - alpha ^ (2 * n + 3) = alpha ^ (2 * n + 2) := by
        calc alpha ^ (2 * n + 1) - alpha ^ (2 * n + 3)
            = alpha ^ (2 * n + 1) * (1 - alpha ^ 2) := by ring
          _ = alpha ^ (2 * n + 1) * alpha := by rw [alpha_sq]; ring
          _ = alpha ^ (2 * n + 2) := by ring
      have hlt : alpha ^ (4 * n + 1) < alpha ^ (2 * n + 2) := alpha_pow_strictAnti (by omega)
      linarith
  · intro i hmono
    rcases f_zero_or_one i with h0 | h1
    · have ⟨_, hhi⟩ := (hmono_zero_iff i (L + 1) (by omega) h0).mp hmono
      have hL : (L + 1 - 1 : ℕ) = L := by omega
      rw [hL, hluc_eq] at hhi
      have hpos : 0 < alpha ^ (4 * n + 1) := alpha_pow_pos _
      linarith [alpha_sq]
    · exact hnot_one_L i h1 (fun j hj => hmono j (by omega))
  · intro i hi hmono
    have ⟨hlo, hhi⟩ := (hmono_L_iff i).mp hmono
    exact min_1b n hn i hi hlo hhi

private lemma case_2a (n : ℕ) (hn : 0 < n) :
    a (Nat.fib (6 * n) / 2) = Nat.fib (6 * n + 3) / 2 - 1 := by
  set d := Nat.fib (6 * n) / 2
  set mL := lucas (6 * n - 3) / 2
  set L := 2 * mL + 2
  set i₀ := Nat.fib (6 * n + 3) / 2 - 1
  set η := alpha ^ (6 * n) / 2
  have hη0 : 0 < η := div_pos (alpha_pow_pos _) (by norm_num)
  have h2η : 2 * η = alpha ^ (6 * n) := by ring
  have h2η0 : 0 < 2 * η := by linarith
  have h2η_le : 2 * η ≤ alpha ^ 2 := by rw [h2η]; exact alpha_pow_anti (by omega)
  have hη_lt : η < alpha - 1 / 2 := by
    have h1 : alpha - 1 / 2 = alpha ^ 3 / 2 := by linarith [alpha_cube]
    have h2 : alpha ^ (6 * n) < alpha ^ 3 := alpha_pow_strictAnti (by omega)
    linarith
  have hL_even : 2 ∣ lucas (6 * n - 3) := by
    have hEq : 6 * n - 3 = 3 * (2 * n - 1) := by omega
    rw [hEq]; exact lucas_mul_three_even (2 * n - 1)
  have h2mL : 2 * mL = lucas (6 * n - 3) := by
    obtain ⟨t, ht⟩ := hL_even
    change 2 * (lucas (6 * n - 3) / 2) = lucas (6 * n - 3)
    omega
  have hd_even : 2 ∣ Nat.fib (6 * n) := by
    have hEq : 6 * n = 3 * (2 * n) := by omega
    rw [hEq]; exact fib_mul_three_even (2 * n)
  have h2d : 2 * d = Nat.fib (6 * n) := by
    obtain ⟨t, ht⟩ := hd_even
    change 2 * (Nat.fib (6 * n) / 2) = Nat.fib (6 * n)
    omega
  have hFprev_odd : Nat.fib (6 * n - 1) % 2 = 1 := by
    have hEq : 6 * n - 1 = 3 * (2 * n - 1) + 2 := by omega
    rw [hEq]; exact fib_mul_three_add_two_odd (2 * n - 1)
  obtain ⟨qF, hqF⟩ : ∃ qF : ℕ, Nat.fib (6 * n - 1) = 2 * qF + 1 :=
    ⟨Nat.fib (6 * n - 1) / 2, by omega⟩
  have hfib_d : (d : ℝ) * alpha = (qF : ℝ) + (1 / 2 - η) := by
    have h := fib_succ_mul_alpha (6 * n - 1)
    have hodd : Odd (6 * n - 1) := ⟨3 * n - 1, by omega⟩
    rw [hodd.neg_one_pow] at h
    have hEq : 6 * n - 1 + 1 = 6 * n := by omega
    rw [hEq] at h
    have h2dR : (2 : ℝ) * (d : ℝ) = (Nat.fib (6 * n) : ℝ) := by exact_mod_cast h2d
    have hqFR : (Nat.fib (6 * n - 1) : ℝ) = 2 * (qF : ℝ) + 1 := by exact_mod_cast hqF
    rw [← h2dR, hqFR, mul_assoc] at h
    linarith only [h, h2η]
  have h2mL_η : (mL : ℝ) * (2 * η) = alpha - 1 / 2 - alpha ^ (12 * n - 3) / 2 := by
    have h2mLR : (2 : ℝ) * (mL : ℝ) = (lucas (6 * n - 3) : ℝ) := by exact_mod_cast h2mL
    have hb := lucas_binet (6 * n - 3)
    have hodd : Odd (6 * n - 3) := ⟨3 * n - 2, by omega⟩
    have hneg : (-alpha) ^ (6 * n - 3) = -(alpha ^ (6 * n - 3)) := by
      rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow]; ring
    rw [hneg] at hb
    have hpow : alpha ^ (6 * n) = alpha ^ (6 * n - 3) * alpha ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have h1 : phi ^ (6 * n - 3) * alpha ^ (6 * n) = alpha ^ 3 := by
      rw [hpow]
      calc phi ^ (6 * n - 3) * (alpha ^ (6 * n - 3) * alpha ^ 3)
          = (phi ^ (6 * n - 3) * alpha ^ (6 * n - 3)) * alpha ^ 3 := by ring
        _ = alpha ^ 3 := by rw [phi_pow_mul_alpha_pow, one_mul]
    have h2 : alpha ^ (6 * n - 3) * alpha ^ (6 * n) = alpha ^ (12 * n - 3) := by
      rw [← pow_add]; congr 1; omega
    have hmul : (lucas (6 * n - 3) : ℝ) * alpha ^ (6 * n) = alpha ^ 3 - alpha ^ (12 * n - 3) := by
      calc (lucas (6 * n - 3) : ℝ) * alpha ^ (6 * n)
          = (phi ^ (6 * n - 3) + -(alpha ^ (6 * n - 3))) * alpha ^ (6 * n) := by rw [hb]
        _ = phi ^ (6 * n - 3) * alpha ^ (6 * n) - alpha ^ (6 * n - 3) * alpha ^ (6 * n) := by ring
        _ = alpha ^ 3 - alpha ^ (12 * n - 3) := by rw [h1, h2]
    have h3 : alpha ^ 3 = 2 * alpha - 1 := alpha_cube
    have h4 : (mL : ℝ) * (2 * η) = ((lucas (6 * n - 3) : ℝ) * alpha ^ (6 * n)) / 2 := by
      rw [h2η, ← h2mLR]; ring
    linarith
  have hfract_even : ∀ i t : ℕ,
      Int.fract (((i + (2 * t) * d : ℕ) + 1 : ℝ) * alpha) =
        Int.fract (Int.fract ((i + 1 : ℝ) * alpha) - (t : ℝ) * (2 * η)) := by
    intro i t
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
    have hx : (i + 1 : ℝ) * alpha = (p : ℝ) + x := by simp only [p, x, Int.fract]; ring
    have h1 : (((i + (2 * t) * d : ℕ) + 1 : ℝ) * alpha) =
        ((p + (t : ℤ) * (2 * (qF : ℤ) + 1) : ℤ) : ℝ) + (x - (t : ℝ) * (2 * η)) := by
      push_cast
      calc (((i : ℝ) + 2 * (t : ℝ) * (d : ℝ)) + 1) * alpha
          = ((i : ℝ) + 1) * alpha + 2 * (t : ℝ) * ((d : ℝ) * alpha) := by ring
        _ = ((p : ℝ) + x) + 2 * (t : ℝ) * ((qF : ℝ) + (1 / 2 - η)) := by rw [hx, hfib_d]
        _ = ((p : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1)) + (x - (t : ℝ) * (2 * η)) := by ring
    rw [h1, Int.fract_intCast_add]
  have hfract_odd : ∀ i t : ℕ,
      Int.fract (((i + (2 * t + 1) * d : ℕ) + 1 : ℝ) * alpha) =
        Int.fract (Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 - η)) - (t : ℝ) * (2 * η)) := by
    intro i t
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    set x1 := Int.fract (x + (1 / 2 - η))
    set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
    set p1 : ℤ := ⌊x + (1 / 2 - η)⌋
    have hx : (i + 1 : ℝ) * alpha = (p : ℝ) + x := by simp only [p, x, Int.fract]; ring
    have hx1 : x + (1 / 2 - η) = (p1 : ℝ) + x1 := by simp only [p1, x1, Int.fract]; ring
    have h1 : (((i + (2 * t + 1) * d : ℕ) + 1 : ℝ) * alpha) =
        ((p + p1 + (t : ℤ) * (2 * (qF : ℤ) + 1) + (qF : ℤ) : ℤ) : ℝ) +
          (x1 - (t : ℝ) * (2 * η)) := by
      push_cast
      calc (((i : ℝ) + (2 * (t : ℝ) + 1) * (d : ℝ)) + 1) * alpha
          = ((i : ℝ) + 1) * alpha + (2 * (t : ℝ) + 1) * ((d : ℝ) * alpha) := by ring
        _ = ((p : ℝ) + x) + (2 * (t : ℝ) + 1) * ((qF : ℝ) + (1 / 2 - η)) := by rw [hx, hfib_d]
        _ = (x + (1 / 2 - η)) + ((p : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1) + (qF : ℝ) - (t : ℝ) * (2 * η)) := by ring
        _ = ((p1 : ℝ) + x1) +
              ((p : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1) + (qF : ℝ) - (t : ℝ) * (2 * η)) := by rw [hx1]
        _ = ((p : ℝ) + (p1 : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1) + (qF : ℝ)) +
              (x1 - (t : ℝ) * (2 * η)) := by ring
    rw [h1, Int.fract_intCast_add]
  have hnot_one_2 : ∀ i, f i = 1 → ¬ mono d i 2 := by
    intro i hfi hmono
    have hx_lt : Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 := (f_eq_one_iff i).mp hfi
    have hx_pos : 0 < Int.fract ((i + 1 : ℝ) * alpha) := by
      simpa using fract_mul_alpha_pos (r := i + 1) (by omega)
    have h1 := hmono 1 (by omega)
    rw [hfi] at h1
    have hlt1 := (f_eq_one_iff (i + 1 * d)).mp h1
    have hstep := hfract_odd i 0
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, mul_zero] at hstep
    rw [hstep] at hlt1
    have hfr_id : Int.fract (Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 - η))) =
        Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 - η) := by
      rw [Int.fract_fract]
      exact Int.fract_eq_self.mpr ⟨by linarith [alpha_sq_lt_half], by linarith [alpha_sq_lt_half]⟩
    rw [hfr_id] at hlt1
    linarith [alpha_sq]
  have hmono_even_odd : ∀ i (me mo : ℕ), 1 ≤ me → 1 ≤ mo → f i = 0 →
      (∀ t < me, f (i + (2 * t) * d) = 0) ∧ (∀ t < mo, f (i + (2 * t + 1) * d) = 0) →
      alpha ^ 2 + ((me - 1 : ℕ) : ℝ) * (2 * η) < Int.fract ((i + 1 : ℝ) * alpha) ∧
      alpha ^ 2 + ((mo - 1 : ℕ) : ℝ) * (2 * η) <
        Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 - η)) := by
    intro i me mo hme hmo _ ⟨he, ho⟩
    constructor
    · rw [← neg_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) h2η0 h2η_le hme]
      intro t ht
      rw [← hfract_even i t]
      exact (f_eq_zero_iff _).mp (he t ht)
    · rw [← neg_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) h2η0 h2η_le hmo]
      intro t ht
      rw [← hfract_odd i t]
      exact (f_eq_zero_iff _).mp (ho t ht)
  have hmono_L_iff : ∀ i, mono d i L ↔
      1 / 2 - alpha ^ (12 * n - 3) / 2 < Int.fract ((i + 1 : ℝ) * alpha) ∧
        Int.fract ((i + 1 : ℝ) * alpha) < 1 / 2 + η := by
    intro i
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    constructor
    · intro hmono
      rcases f_zero_or_one i with h0 | h1
      · have he : ∀ t < mL + 1, f (i + (2 * t) * d) = 0 := fun t ht => by
          rw [hmono (2 * t) (by omega), h0]
        have ho : ∀ t < mL + 1, f (i + (2 * t + 1) * d) = 0 := fun t ht => by
          rw [hmono (2 * t + 1) (by omega), h0]
        obtain ⟨hxe, hxo⟩ := hmono_even_odd i (mL + 1) (mL + 1) (by omega) (by omega) h0 ⟨he, ho⟩
        simp only [Nat.add_sub_cancel] at hxe hxo
        have hlt_pow : alpha ^ (12 * n - 3) < alpha ^ (6 * n) :=
          alpha_pow_strictAnti (by omega)
        by_cases hx_hi : x < 1 / 2 + η
        · exact ⟨by linarith [h2mL_η, alpha_sq], hx_hi⟩
        · push Not at hx_hi
          have hfr1 : Int.fract (x + (1 / 2 - η)) = x - 1 / 2 - η := by
            have h1 : x + (1 / 2 - η) = (1 : ℤ) + (x - 1 / 2 - η) := by push_cast; ring
            conv_lhs => rw [h1]
            rw [Int.fract_intCast_add]
            exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          rw [hfr1] at hxo
          linarith [h2mL_η, alpha_sq, h2η]
      · exact False.elim (hnot_one_2 i h1 (fun j hj => hmono j (by omega)))
    · rintro ⟨hlo, hhi⟩
      have h0 : f i = 0 := by
        rw [f_eq_zero_iff]
        have h1 : alpha ^ (12 * n - 3) / 2 < alpha - 1 / 2 := by
          have : alpha ^ (12 * n - 3) < alpha ^ 3 := alpha_pow_strictAnti (by omega)
          linarith [alpha_cube]
        linarith [alpha_sq]
      have hfr1 : Int.fract (x + (1 / 2 - η)) = x + 1 / 2 - η := by
        have h1 : 0 ≤ x + 1 / 2 - η := by linarith [alpha_sq]
        have h2 : x + 1 / 2 - η < 1 := by linarith
        simpa [sub_eq_add_neg, add_assoc] using Int.fract_eq_self.mpr ⟨h1, h2⟩
      have he : ∀ t < mL + 1, f (i + (2 * t) * d) = 0 := by
        have h := (neg_step_zero_iff hx0 hx1 h2η0 h2η_le (k := mL + 1) (by omega)).mpr
          (by simp only [Nat.add_sub_cancel]; linarith [h2mL_η, alpha_sq])
        intro t ht
        exact (f_eq_zero_iff _).mpr (by rw [hfract_even i t]; exact h t ht)
      have ho : ∀ t < mL + 1, f (i + (2 * t + 1) * d) = 0 := by
        have h := (neg_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _)
          h2η0 h2η_le (k := mL + 1) (by omega)).mpr
          (by rw [hfr1]; simp only [Nat.add_sub_cancel]; linarith [h2mL_η, alpha_sq, hη_lt, alpha_lt_one])
        intro t ht
        exact (f_eq_zero_iff _).mpr (by rw [hfract_odd i t]; exact h t ht)
      intro j hj
      rw [h0]
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : t + t = 2 * t := by omega
        rw [this]
        exact he t (by omega)
      · exact ho t (by omega)
  apply a_eq_of_spec (L := L)
  · rw [hmono_L_iff]
    have hF3_even : 2 ∣ Nat.fib (6 * n + 3) := by
      have hEq : 6 * n + 3 = 3 * (2 * n + 1) := by omega
      rw [hEq]; exact fib_mul_three_even (2 * n + 1)
    have hF3_ge : 34 ≤ Nat.fib (6 * n + 3) := by
      calc 34 = Nat.fib 9 := fib_vals.2.2.2.2.2.1.symm
        _ ≤ Nat.fib (6 * n + 3) := Nat.fib_mono (by omega)
    have h2i0 : 2 * (i₀ + 1) = Nat.fib (6 * n + 3) := by
      obtain ⟨t, ht⟩ := hF3_even
      change 2 * (Nat.fib (6 * n + 3) / 2 - 1 + 1) = Nat.fib (6 * n + 3)
      omega
    have hF2_odd : Nat.fib (6 * n + 2) % 2 = 1 := by
      have hEq : 6 * n + 2 = 3 * (2 * n) + 2 := by omega
      rw [hEq]; exact fib_mul_three_add_two_odd (2 * n)
    obtain ⟨q2, hq2⟩ : ∃ q2 : ℕ, Nat.fib (6 * n + 2) = 2 * q2 + 1 :=
      ⟨Nat.fib (6 * n + 2) / 2, by omega⟩
    have hfib3 : (Nat.fib (6 * n + 3) : ℝ) * alpha - (Nat.fib (6 * n + 2) : ℝ) =
        alpha ^ (6 * n + 3) := by
      have h := fib_succ_mul_alpha (6 * n + 2)
      have hev : Even (6 * n + 2) := ⟨3 * n + 1, by omega⟩
      rw [hev.neg_one_pow] at h
      have hEq : 6 * n + 2 + 1 = 6 * n + 3 := by omega
      rw [hEq] at h
      linarith
    have hfr : Int.fract (((i₀ : ℝ) + 1) * alpha) = 1 / 2 + alpha ^ (6 * n + 3) / 2 := by
      have h2R : (2 : ℝ) * ((i₀ : ℝ) + 1) = (Nat.fib (6 * n + 3) : ℝ) := by
        exact_mod_cast h2i0
      have hq2R : (Nat.fib (6 * n + 2) : ℝ) = 2 * (q2 : ℝ) + 1 := by exact_mod_cast hq2
      rw [← h2R, hq2R, mul_assoc] at hfib3
      have h1 : ((i₀ : ℝ) + 1) * alpha = (q2 : ℤ) + (1 / 2 + alpha ^ (6 * n + 3) / 2) := by
        push_cast; linarith only [hfib3]
      rw [h1, Int.fract_intCast_add]
      have hp : 0 < alpha ^ (6 * n + 3) := alpha_pow_pos _
      exact Int.fract_eq_self.mpr ⟨by linarith,
        by linarith [alpha_pow_lt_one (k := 6 * n + 3) (by omega)]⟩
    rw [hfr]
    constructor
    · have hp1 : 0 < alpha ^ (12 * n - 3) := alpha_pow_pos _
      have hp2 : 0 < alpha ^ (6 * n + 3) := alpha_pow_pos _
      linarith only [hp1, hp2]
    · have hlt : alpha ^ (6 * n + 3) < alpha ^ (6 * n) := alpha_pow_strictAnti (by omega)
      linarith only [hlt, h2η]
  · intro i hmono
    have ⟨_, hhi⟩ := (hmono_L_iff i).mp (fun j hj => hmono j (by omega))
    rcases f_zero_or_one i with h0 | h1
    · have he : ∀ t < mL + 2, f (i + (2 * t) * d) = 0 := fun t ht => by
        rw [hmono (2 * t) (by omega), h0]
      have ho : ∀ t < mL + 1, f (i + (2 * t + 1) * d) = 0 := fun t ht => by
        rw [hmono (2 * t + 1) (by omega), h0]
      obtain ⟨hxe, _⟩ := hmono_even_odd i (mL + 2) (mL + 1) (by omega) (by omega) h0 ⟨he, ho⟩
      have hEq : mL + 2 - 1 = mL + 1 := by omega
      rw [hEq] at hxe
      push_cast at hxe
      rw [add_mul, one_mul] at hxe
      have hlt_pow : alpha ^ (12 * n - 3) < alpha ^ (6 * n) := alpha_pow_strictAnti (by omega)
      linarith only [hxe, hhi, h2mL_η, alpha_sq, h2η, hlt_pow]
    · exact hnot_one_2 i h1 (fun j hj => hmono j (by omega))
  · intro i hi hmono
    have ⟨hlo, hhi⟩ := (hmono_L_iff i).mp hmono
    exact min_2a n hn i hi hlo hhi

private lemma case_2b (n : ℕ) (hn : 0 < n) :
    a (Nat.fib (6 * n - 3) / 2) = Nat.fib (6 * n) / 2 - 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 := case_1a 1 (by omega)
    have hL : Nat.fib (6 * 1 - 3) / 2 = Nat.fib (2 * 1) := by
      simp [fib_vals.1, fib_vals.2.1]
    have hR : Nat.fib (6 * 1) / 2 - 2 = Nat.fib (4 * 1) - 1 := by
      simp [fib_vals.2.2.1, fib_vals.2.2.2.2.1]
    rw [hL, hR]
    exact h1
  have hn2 : 2 ≤ n := by omega
  set d := Nat.fib (6 * n - 3) / 2
  set mL := lucas (6 * n - 6) / 2
  set L := 2 * mL + 2
  set i₀ := Nat.fib (6 * n) / 2 - 2
  set η := alpha ^ (6 * n - 3) / 2
  have hη0 : 0 < η := div_pos (alpha_pow_pos _) (by norm_num)
  have h2η : 2 * η = alpha ^ (6 * n - 3) := by ring
  have h2η0 : 0 < 2 * η := by linarith
  have h2η_lt : 2 * η < alpha ^ 2 := by rw [h2η]; exact alpha_pow_strictAnti (by omega)
  have hη_lt : η < alpha - 1 / 2 := by
    have h1 : alpha - 1 / 2 = alpha ^ 3 / 2 := by linarith [alpha_cube]
    have h2 : alpha ^ (6 * n - 3) < alpha ^ 3 := alpha_pow_strictAnti (by omega)
    linarith
  have hη_lt_half : η < 1 / 2 := by linarith [alpha_lt_one]
  have hL_even : 2 ∣ lucas (6 * n - 6) := by
    have hEq : 6 * n - 6 = 3 * (2 * n - 2) := by omega
    rw [hEq]; exact lucas_mul_three_even (2 * n - 2)
  have h2mL : 2 * mL = lucas (6 * n - 6) := by
    obtain ⟨t, ht⟩ := hL_even
    change 2 * (lucas (6 * n - 6) / 2) = lucas (6 * n - 6)
    omega
  have hd_even : 2 ∣ Nat.fib (6 * n - 3) := by
    have hEq : 6 * n - 3 = 3 * (2 * n - 1) := by omega
    rw [hEq]; exact fib_mul_three_even (2 * n - 1)
  have h2d : 2 * d = Nat.fib (6 * n - 3) := by
    obtain ⟨t, ht⟩ := hd_even
    change 2 * (Nat.fib (6 * n - 3) / 2) = Nat.fib (6 * n - 3)
    omega
  have hFprev_odd : Nat.fib (6 * n - 4) % 2 = 1 := by
    have hEq : 6 * n - 4 = 3 * (2 * n - 2) + 2 := by omega
    rw [hEq]; exact fib_mul_three_add_two_odd (2 * n - 2)
  obtain ⟨qF, hqF⟩ : ∃ qF : ℕ, Nat.fib (6 * n - 4) = 2 * qF + 1 :=
    ⟨Nat.fib (6 * n - 4) / 2, by omega⟩
  have hfib_d : (d : ℝ) * alpha = (qF : ℝ) + (1 / 2 + η) := by
    have h := fib_succ_mul_alpha (6 * n - 4)
    have hev : Even (6 * n - 4) := ⟨3 * n - 2, by omega⟩
    rw [hev.neg_one_pow] at h
    have hEq : 6 * n - 4 + 1 = 6 * n - 3 := by omega
    rw [hEq] at h
    have h2dR : (2 : ℝ) * (d : ℝ) = (Nat.fib (6 * n - 3) : ℝ) := by exact_mod_cast h2d
    have hqFR : (Nat.fib (6 * n - 4) : ℝ) = 2 * (qF : ℝ) + 1 := by exact_mod_cast hqF
    rw [← h2dR, hqFR, mul_assoc] at h
    linarith only [h, h2η]
  have h2mL_η : (mL : ℝ) * (2 * η) = alpha - 1 / 2 + alpha ^ (12 * n - 9) / 2 := by
    have h2mLR : (2 : ℝ) * (mL : ℝ) = (lucas (6 * n - 6) : ℝ) := by exact_mod_cast h2mL
    have hb := lucas_binet (6 * n - 6)
    have hev : Even (6 * n - 6) := ⟨3 * n - 3, by omega⟩
    have hpos1 : (-alpha) ^ (6 * n - 6) = alpha ^ (6 * n - 6) := by
      rw [neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow]; ring
    rw [hpos1] at hb
    have hpow : alpha ^ (6 * n - 3) = alpha ^ (6 * n - 6) * alpha ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have h1 : phi ^ (6 * n - 6) * alpha ^ (6 * n - 3) = alpha ^ 3 := by
      rw [hpow]
      calc phi ^ (6 * n - 6) * (alpha ^ (6 * n - 6) * alpha ^ 3)
          = (phi ^ (6 * n - 6) * alpha ^ (6 * n - 6)) * alpha ^ 3 := by ring
        _ = alpha ^ 3 := by rw [phi_pow_mul_alpha_pow, one_mul]
    have h2 : alpha ^ (6 * n - 6) * alpha ^ (6 * n - 3) = alpha ^ (12 * n - 9) := by
      rw [← pow_add]; congr 1; omega
    have hmul : (lucas (6 * n - 6) : ℝ) * alpha ^ (6 * n - 3) =
        alpha ^ 3 + alpha ^ (12 * n - 9) := by
      calc (lucas (6 * n - 6) : ℝ) * alpha ^ (6 * n - 3)
          = (phi ^ (6 * n - 6) + alpha ^ (6 * n - 6)) * alpha ^ (6 * n - 3) := by rw [hb]
        _ = phi ^ (6 * n - 6) * alpha ^ (6 * n - 3) + alpha ^ (6 * n - 6) * alpha ^ (6 * n - 3) := by ring
        _ = alpha ^ 3 + alpha ^ (12 * n - 9) := by rw [h1, h2]
    have h3 : alpha ^ 3 = 2 * alpha - 1 := alpha_cube
    have h4 : (mL : ℝ) * (2 * η) = ((lucas (6 * n - 6) : ℝ) * alpha ^ (6 * n - 3)) / 2 := by
      rw [h2η, ← h2mLR]; ring
    linarith
  have hfract_even : ∀ i t : ℕ,
      Int.fract (((i + (2 * t) * d : ℕ) + 1 : ℝ) * alpha) =
        Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (t : ℝ) * (2 * η)) := by
    intro i t
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
    have hx : (i + 1 : ℝ) * alpha = (p : ℝ) + x := by simp only [p, x, Int.fract]; ring
    have h1 : (((i + (2 * t) * d : ℕ) + 1 : ℝ) * alpha) =
        ((p + (t : ℤ) * (2 * (qF : ℤ) + 1) : ℤ) : ℝ) + (x + (t : ℝ) * (2 * η)) := by
      push_cast
      calc (((i : ℝ) + 2 * (t : ℝ) * (d : ℝ)) + 1) * alpha
          = ((i : ℝ) + 1) * alpha + 2 * (t : ℝ) * ((d : ℝ) * alpha) := by ring
        _ = ((p : ℝ) + x) + 2 * (t : ℝ) * ((qF : ℝ) + (1 / 2 + η)) := by rw [hx, hfib_d]
        _ = ((p : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1)) + (x + (t : ℝ) * (2 * η)) := by ring
    rw [h1, Int.fract_intCast_add]
  have hfract_odd : ∀ i t : ℕ,
      Int.fract (((i + (2 * t + 1) * d : ℕ) + 1 : ℝ) * alpha) =
        Int.fract (Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 + η)) + (t : ℝ) * (2 * η)) := by
    intro i t
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    set x1 := Int.fract (x + (1 / 2 + η))
    set p : ℤ := ⌊(i + 1 : ℝ) * alpha⌋
    set p1 : ℤ := ⌊x + (1 / 2 + η)⌋
    have hx : (i + 1 : ℝ) * alpha = (p : ℝ) + x := by simp only [p, x, Int.fract]; ring
    have hx1 : x + (1 / 2 + η) = (p1 : ℝ) + x1 := by simp only [p1, x1, Int.fract]; ring
    have h1 : (((i + (2 * t + 1) * d : ℕ) + 1 : ℝ) * alpha) =
        ((p + p1 + (t : ℤ) * (2 * (qF : ℤ) + 1) + (qF : ℤ) : ℤ) : ℝ) +
          (x1 + (t : ℝ) * (2 * η)) := by
      push_cast
      calc (((i : ℝ) + (2 * (t : ℝ) + 1) * (d : ℝ)) + 1) * alpha
          = ((i : ℝ) + 1) * alpha + (2 * (t : ℝ) + 1) * ((d : ℝ) * alpha) := by ring
        _ = ((p : ℝ) + x) + (2 * (t : ℝ) + 1) * ((qF : ℝ) + (1 / 2 + η)) := by rw [hx, hfib_d]
        _ = (x + (1 / 2 + η)) + ((p : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1) + (qF : ℝ) + (t : ℝ) * (2 * η)) := by ring
        _ = ((p1 : ℝ) + x1) +
              ((p : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1) + (qF : ℝ) + (t : ℝ) * (2 * η)) := by rw [hx1]
        _ = ((p : ℝ) + (p1 : ℝ) + (t : ℝ) * (2 * (qF : ℝ) + 1) + (qF : ℝ)) +
              (x1 + (t : ℝ) * (2 * η)) := by ring
    rw [h1, Int.fract_intCast_add]
  have hnot_one_2 : ∀ i, f i = 1 → ¬ mono d i 2 := by
    intro i hfi hmono
    have hx_lt : Int.fract ((i + 1 : ℝ) * alpha) < alpha ^ 2 := (f_eq_one_iff i).mp hfi
    have hx_pos : 0 < Int.fract ((i + 1 : ℝ) * alpha) := by
      simpa using fract_mul_alpha_pos (r := i + 1) (by omega)
    have h1 := hmono 1 (by omega)
    rw [hfi] at h1
    have hlt1 := (f_eq_one_iff (i + 1 * d)).mp h1
    have hstep := hfract_odd i 0
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, mul_zero] at hstep
    rw [hstep] at hlt1
    have hfr_id : Int.fract (Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 + η))) =
        Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 + η) := by
      rw [Int.fract_fract]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [alpha_sq]⟩
    rw [hfr_id] at hlt1
    linarith [alpha_sq_lt_half]
  have hmono_even_odd : ∀ i (me mo : ℕ), 1 ≤ me → 1 ≤ mo → f i = 0 →
      (∀ t < me, f (i + (2 * t) * d) = 0) ∧ (∀ t < mo, f (i + (2 * t + 1) * d) = 0) →
      (alpha ^ 2 < Int.fract ((i + 1 : ℝ) * alpha) ∧
        Int.fract ((i + 1 : ℝ) * alpha) + ((me - 1 : ℕ) : ℝ) * (2 * η) < 1) ∧
      (alpha ^ 2 < Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 + η)) ∧
        Int.fract (Int.fract ((i + 1 : ℝ) * alpha) + (1 / 2 + η)) +
          ((mo - 1 : ℕ) : ℝ) * (2 * η) < 1) := by
    intro i me mo hme hmo _ ⟨he, ho⟩
    constructor
    · rw [← pos_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) h2η0 h2η_lt hme]
      intro t ht
      rw [← hfract_even i t]
      exact (f_eq_zero_iff _).mp (he t ht)
    · rw [← pos_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _) h2η0 h2η_lt hmo]
      intro t ht
      rw [← hfract_odd i t]
      exact (f_eq_zero_iff _).mp (ho t ht)
  have hmono_L_iff : ∀ i, mono d i L ↔
      1 / 2 + alpha ^ 2 - η < Int.fract ((i + 1 : ℝ) * alpha) ∧
        Int.fract ((i + 1 : ℝ) * alpha) < 1 / 2 + alpha ^ 2 - alpha ^ (12 * n - 9) / 2 := by
    intro i
    set x := Int.fract ((i + 1 : ℝ) * alpha)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    constructor
    · intro hmono
      rcases f_zero_or_one i with h0 | h1
      · have he : ∀ t < mL + 1, f (i + (2 * t) * d) = 0 := fun t ht => by
          rw [hmono (2 * t) (by omega), h0]
        have ho : ∀ t < mL + 1, f (i + (2 * t + 1) * d) = 0 := fun t ht => by
          rw [hmono (2 * t + 1) (by omega), h0]
        obtain ⟨⟨hxlo, hxe⟩, ⟨hx1lo, hxo⟩⟩ :=
          hmono_even_odd i (mL + 1) (mL + 1) (by omega) (by omega) h0 ⟨he, ho⟩
        simp only [Nat.add_sub_cancel] at hxe hxo
        by_cases hx_lo : x < 1 / 2 - η
        · have hfr1 : Int.fract (x + (1 / 2 + η)) = x + 1 / 2 + η := by
            rw [← add_assoc]
            exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          rw [hfr1] at hxo
          have hpos : 0 < alpha ^ (12 * n - 9) := alpha_pow_pos _
          linarith [h2mL_η, alpha_sq]
        · push Not at hx_lo
          have hfr1 : Int.fract (x + (1 / 2 + η)) = x - 1 / 2 + η := by
            have h1 : x + (1 / 2 + η) = (1 : ℤ) + (x - 1 / 2 + η) := by push_cast; ring
            conv_lhs => rw [h1]
            rw [Int.fract_intCast_add]
            exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [hη_lt_half]⟩
          rw [hfr1] at hx1lo
          exact ⟨by linarith, by linarith [h2mL_η, alpha_sq]⟩
      · exact False.elim (hnot_one_2 i h1 (fun j hj => hmono j (by omega)))
    · rintro ⟨hlo, hhi⟩
      have h0 : f i = 0 := by
        rw [f_eq_zero_iff]
        linarith [hη_lt_half]
      have hfr1 : Int.fract (x + (1 / 2 + η)) = x - 1 / 2 + η := by
        have h1 : x + (1 / 2 + η) = (1 : ℤ) + (x - 1 / 2 + η) := by push_cast; ring
        conv_lhs => rw [h1]
        rw [Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith [alpha_pow_pos 2], by linarith [hη_lt_half]⟩
      have he : ∀ t < mL + 1, f (i + (2 * t) * d) = 0 := by
        have h := (pos_step_zero_iff hx0 hx1 h2η0 h2η_lt (k := mL + 1) (by omega)).mpr
          ⟨by linarith [hη_lt_half],
            by simp only [Nat.add_sub_cancel]; linarith [h2mL_η, alpha_sq]⟩
        intro t ht
        exact (f_eq_zero_iff _).mpr (by rw [hfract_even i t]; exact h t ht)
      have ho : ∀ t < mL + 1, f (i + (2 * t + 1) * d) = 0 := by
        have h := (pos_step_zero_iff (Int.fract_nonneg _) (Int.fract_lt_one _)
          h2η0 h2η_lt (k := mL + 1) (by omega)).mpr
          ⟨by rw [hfr1]; linarith,
            by rw [hfr1]; simp only [Nat.add_sub_cancel]; linarith [h2mL_η, alpha_sq, hη_lt_half]⟩
        intro t ht
        exact (f_eq_zero_iff _).mpr (by rw [hfract_odd i t]; exact h t ht)
      intro j hj
      rw [h0]
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : t + t = 2 * t := by omega
        rw [this]
        exact he t (by omega)
      · exact ho t (by omega)
  apply a_eq_of_spec (L := L)
  · rw [hmono_L_iff]
    have hF6_even : 2 ∣ Nat.fib (6 * n) := by
      have hEq : 6 * n = 3 * (2 * n) := by omega
      rw [hEq]; exact fib_mul_three_even (2 * n)
    have hF6_ge : 144 ≤ Nat.fib (6 * n) := by
      calc 144 = Nat.fib 12 := fib_vals.2.2.2.2.2.2.symm
        _ ≤ Nat.fib (6 * n) := Nat.fib_mono (by omega)
    have h2i0 : 2 * (i₀ + 2) = Nat.fib (6 * n) := by
      obtain ⟨t, ht⟩ := hF6_even
      change 2 * (Nat.fib (6 * n) / 2 - 2 + 2) = Nat.fib (6 * n)
      omega
    have hF5_odd : Nat.fib (6 * n - 1) % 2 = 1 := by
      have hEq : 6 * n - 1 = 3 * (2 * n - 1) + 2 := by omega
      rw [hEq]; exact fib_mul_three_add_two_odd (2 * n - 1)
    obtain ⟨q5, hq5⟩ : ∃ q5 : ℕ, Nat.fib (6 * n - 1) = 2 * q5 + 1 :=
      ⟨Nat.fib (6 * n - 1) / 2, by omega⟩
    have hfib6 : (Nat.fib (6 * n) : ℝ) * alpha - (Nat.fib (6 * n - 1) : ℝ) =
        -(alpha ^ (6 * n)) := by
      have h := fib_succ_mul_alpha (6 * n - 1)
      have hodd : Odd (6 * n - 1) := ⟨3 * n - 1, by omega⟩
      rw [hodd.neg_one_pow] at h
      have hEq6 : 6 * n - 1 + 1 = 6 * n := by omega
      rw [hEq6] at h
      linarith
    have hfr : Int.fract (((i₀ : ℝ) + 1) * alpha) =
        1 / 2 + alpha ^ 2 - alpha ^ (6 * n) / 2 := by
      have h2R : (2 : ℝ) * ((i₀ : ℝ) + 2) = (Nat.fib (6 * n) : ℝ) := by
        exact_mod_cast h2i0
      have hq5R : (Nat.fib (6 * n - 1) : ℝ) = 2 * (q5 : ℝ) + 1 := by exact_mod_cast hq5
      rw [← h2R, hq5R] at hfib6
      have hsub : (2 : ℝ) * (((i₀ : ℝ) + 1) * alpha) =
          (2 : ℝ) * ((i₀ : ℝ) + 2) * alpha - 2 * alpha := by ring
      have h1 : ((i₀ : ℝ) + 1) * alpha =
          (((q5 : ℤ) - 1 : ℤ) : ℝ) + (1 / 2 + alpha ^ 2 - alpha ^ (6 * n) / 2) := by
        push_cast; linarith only [hfib6, hsub, alpha_sq]
      rw [h1, Int.fract_intCast_add]
      have hlt6 : alpha ^ (6 * n) / 2 < 1 / 2 := by
        linarith only [alpha_pow_lt_one (k := 6 * n) (by omega)]
      exact Int.fract_eq_self.mpr ⟨by linarith only [hlt6, alpha_pow_pos 2],
        by linarith only [alpha_sq_lt_half, alpha_pow_pos (6 * n)]⟩
    rw [hfr]
    have hlt1 : alpha ^ (6 * n) < alpha ^ (6 * n - 3) := alpha_pow_strictAnti (by omega)
    have hlt2 : alpha ^ (12 * n - 9) < alpha ^ (6 * n) := alpha_pow_strictAnti (by omega)
    constructor
    · linarith only [hlt1, h2η]
    · linarith only [hlt2]
  · intro i hmono
    have ⟨hlo, _⟩ := (hmono_L_iff i).mp (fun j hj => hmono j (by omega))
    rcases f_zero_or_one i with h0 | h1
    · have he : ∀ t < mL + 2, f (i + (2 * t) * d) = 0 := fun t ht => by
        rw [hmono (2 * t) (by omega), h0]
      have ho : ∀ t < mL + 1, f (i + (2 * t + 1) * d) = 0 := fun t ht => by
        rw [hmono (2 * t + 1) (by omega), h0]
      obtain ⟨⟨_, hxe⟩, _⟩ := hmono_even_odd i (mL + 2) (mL + 1) (by omega) (by omega) h0 ⟨he, ho⟩
      have hEq : mL + 2 - 1 = mL + 1 := by omega
      rw [hEq] at hxe
      push_cast at hxe
      have hmul : ((mL : ℝ) + 1) * (2 * η) = (mL : ℝ) * (2 * η) + 2 * η := by ring
      rw [hmul] at hxe
      have hpos : 0 < alpha ^ (12 * n - 9) := alpha_pow_pos _
      linarith only [hxe, hlo, h2mL_η, alpha_sq, hη0, hpos]
    · exact hnot_one_2 i h1 (fun j hj => hmono j (by omega))
  · intro i hi hmono
    have ⟨hlo, hhi⟩ := (hmono_L_iff i).mp hmono
    exact min_2b n hn2 i hi hlo hhi

end ProofA364648

theorem OMA.solution : type_of% @OMA.S_oeis_a364648.main := fun n hn =>
  ⟨ProofA364648.case_1a n hn, ProofA364648.case_1b n hn,
   ProofA364648.case_2a n hn, ProofA364648.case_2b n hn⟩
