import OMAStatements.S_oeis_a220672

namespace OMA.Aux_oeis_a220672

open Polynomial OMA.S_oeis_a220672

/-- The pair (D_n, c_n) with D_0 = 0, c_0 = 1, D_(n+1) = D_n + c_n and
c_(n+1) = (1 - y) * c_n + 1 - y * D_n. -/
def DC {R : Type*} [CommRing R] (y : R) : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 => ((DC y n).1 + (DC y n).2, (1 - y) * (DC y n).2 + 1 - y * (DC y n).1)

/-- The closed form of h in terms of y = x^2 and D. -/
def hp {R : Type*} [CommRing R] (y D : R) : R :=
  -14 + (1 + y) * (20 * D - 15 * y * D ^ 2 + 3 * y ^ 2 * D ^ 3)

theorem inv_DC {R : Type*} [CommRing R] (y : R) : ∀ n : ℕ,
    (DC y n).2 ^ 2 - (DC y n).2 - 2 * (DC y n).1 + y * (DC y n).1 ^ 2
      + y * (DC y n).1 * (DC y n).2 = 0
  | 0 => by simp [DC]
  | n + 1 => by
    have ih := inv_DC y n
    simp only [DC]
    linear_combination ih

theorem ident_DC {R : Type*} [CommRing R] (y : R) : ∀ n : ℕ,
    -((y - 3) * (y ^ 2 - 5 * y + 5)) * ∑ j ∈ Finset.range n, (DC y j).2 ^ 5
      = (hp y (DC y n).1 - 3 * (1 - y * (DC y n).1) + 8 * (1 - y * (DC y n).1) ^ 2
          + 4 * (1 - y * (DC y n).1) ^ 3) * (DC y n).1 ^ 2
  | 0 => by simp [DC]
  | n + 1 => by
    have ih := ident_DC y n
    have hi := inv_DC y n
    rw [Finset.sum_range_succ]
    simp only [DC, hp] at ih ⊢
    linear_combination ih + 5 * (DC y n).2 * ((DC y n).1 ^ 2 * y ^ 2 - 3 * (DC y n).1 ^ 2 * y
      + (DC y n).1 * (DC y n).2 * y ^ 2 - 3 * (DC y n).1 * (DC y n).2 * y - 2 * (DC y n).1 * y
      + 6 * (DC y n).1 + (DC y n).2 ^ 2 * y ^ 2 - 4 * (DC y n).2 ^ 2 * y + 3 * (DC y n).2 ^ 2
      - (DC y n).2 * y + 3 * (DC y n).2 - 1) * hi

theorem DC_aeval (y : RatFunc ℚ) : ∀ n : ℕ,
    aeval y (DC (X : ℤ[X]) n).1 = (DC y n).1 ∧ aeval y (DC (X : ℤ[X]) n).2 = (DC y n).2
  | 0 => by simp [DC]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := DC_aeval y n
    simp [DC, h1, h2]

theorem Sx_add_two (n : ℤ) : Sx (n + 2) = RatFunc.X * Sx (n + 1) - Sx n := by
  simp [Sx, Chebyshev.S_add_two, RatFunc.algebraMap_X]

theorem key (n : ℕ) :
    RatFunc.X ^ 2 * (DC ((RatFunc.X : RatFunc ℚ) ^ 2) n).1 = 1 - (-1) ^ n * Sx (2 * (n : ℤ)) ∧
    RatFunc.X * (DC ((RatFunc.X : RatFunc ℚ) ^ 2) n).2 = (-1) ^ n * Sx (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp [DC, Sx, RatFunc.algebraMap_X]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : Sx (2 * ((n : ℤ) + 1)) = RatFunc.X * Sx (2 * n + 1) - Sx (2 * n) := by
      rw [← Sx_add_two]; ring_nf
    have e2 : Sx (2 * ((n : ℤ) + 1) + 1) = RatFunc.X * Sx (2 * ((n : ℤ) + 1)) - Sx (2 * n + 1) := by
      have := Sx_add_two (2 * (n : ℤ) + 1)
      rw [show 2 * (n : ℤ) + 1 + 2 = 2 * ((n : ℤ) + 1) + 1 by ring,
        show 2 * (n : ℤ) + 1 + 1 = 2 * ((n : ℤ) + 1) by ring] at this
      exact this
    simp only [DC]
    push_cast
    rw [e2, e1, pow_succ (-1 : RatFunc ℚ) n]
    constructor
    · linear_combination h1 + RatFunc.X * h2
    · linear_combination (1 - RatFunc.X ^ 2) * h2 - RatFunc.X * h1

theorem d_ne_zero (n : ℕ) (hn : 1 ≤ n) : (DC ((RatFunc.X : RatFunc ℚ) ^ 2) n).1 ≠ 0 := by
  intro h0
  have h1 := (key n).1
  rw [h0, mul_zero] at h1
  have h2 : Sx (2 * (n : ℤ)) = (-1) ^ n := by
    rcases neg_one_pow_eq_or (RatFunc ℚ) n with h | h <;> rw [h] at h1 ⊢ <;>
      first | linear_combination h1 | linear_combination -h1
  have h3 : Chebyshev.S ℚ (2 * (n : ℤ)) = (-1) ^ n := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_pow, map_neg, map_one]
    exact h2
  have h4 := congrArg (Polynomial.eval 2) h3
  rw [Chebyshev.S_eval_two] at h4
  simp only [eval_pow, eval_neg, eval_one] at h4
  push_cast at h4
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  rcases neg_one_pow_eq_or ℚ n with h | h <;> rw [h] at h4 <;> linarith

theorem sum_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : RatFunc ℚ) ^ k * (Sx (2 * (k : ℤ) - 1) / RatFunc.X) ^ (2 * 2 + 1)
      = -∑ j ∈ Finset.range n, (DC ((RatFunc.X : RatFunc ℚ) ^ 2) j).2 ^ 5 := by
  rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
  have h0 : Sx (2 * ((0 : ℕ) : ℤ) - 1) = 0 := by simp [Sx, Chebyshev.S_neg_one]
  rw [h0, zero_div, zero_pow (by norm_num), mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have e : 2 * ((j + 1 : ℕ) : ℤ) - 1 = 2 * (j : ℤ) + 1 := by push_cast; ring
  rw [e]
  have h2 := (key j).2
  have hS : Sx (2 * (j : ℤ) + 1) / RatFunc.X = (-1) ^ j * (DC ((RatFunc.X : RatFunc ℚ) ^ 2) j).2 := by
    rw [div_eq_iff hx]
    rcases neg_one_pow_eq_or (RatFunc ℚ) j with h | h <;> rw [h] at h2 ⊢ <;>
      first | linear_combination h2 | linear_combination -h2
  rw [hS]
  rcases neg_one_pow_eq_or (RatFunc ℚ) j with h | h <;> rw [pow_succ, h] <;> ring

theorem deg_aux : ∀ n : ℕ, (DC (X : ℤ[X]) n).1.natDegree ≤ n ∧ (DC (X : ℤ[X]) n).1.coeff n = 0 ∧
    (DC (X : ℤ[X]) n).2.natDegree ≤ n ∧ (DC (X : ℤ[X]) n).2.coeff n = (-1) ^ n
  | 0 => by simp [DC]
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := deg_aux n
    simp only [DC]
    have hc : (DC (X : ℤ[X]) n).2.coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hd : (DC (X : ℤ[X]) n).1.coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have e : (1 - X) * (DC (X : ℤ[X]) n).2 + 1 - X * (DC (X : ℤ[X]) n).1
        = (DC (X : ℤ[X]) n).2 - X * (DC (X : ℤ[X]) n).2 + 1 - X * (DC (X : ℤ[X]) n).1 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le (h1.trans (by omega)) (h3.trans (by omega))
    · rw [coeff_add, hc, hd, add_zero]
    · rw [e]
      have a1 : (X * (DC (X : ℤ[X]) n).2).natDegree ≤ n + 1 := by
        have := natDegree_mul_le_of_le (natDegree_X_le (R := ℤ)) h3
        omega
      have a2 : (X * (DC (X : ℤ[X]) n).1).natDegree ≤ n + 1 := by
        have := natDegree_mul_le_of_le (natDegree_X_le (R := ℤ)) h1
        omega
      have a3 : (1 : ℤ[X]).natDegree ≤ n + 1 := by simp
      have b1 := natDegree_sub_le_of_le (h3.trans (Nat.le_succ n)) a1
      have b2 := natDegree_add_le_of_degree_le (b1.trans (by simp)) a3
      have b3 := natDegree_sub_le_of_le b2 a2
      simpa using b3
    · rw [e, coeff_sub, coeff_add, coeff_sub, coeff_X_mul, coeff_X_mul, hc, h2, h4, coeff_one]
      simp [pow_succ]

theorem deg_h (n : ℕ) (hn : 1 ≤ n) : (hp (X : ℤ[X]) (DC X n).1).natDegree = 3 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := deg_aux m
  have hDdeg : (DC (X : ℤ[X]) (m + 1)).1.natDegree ≤ m := by
    simp only [DC]; exact natDegree_add_le_of_degree_le h1 h3
  have hDc : (DC (X : ℤ[X]) (m + 1)).1.coeff m = (-1) ^ m := by
    simp only [DC]; rw [coeff_add, h2, h4, zero_add]
  set D := (DC (X : ℤ[X]) (m + 1)).1 with hD
  have hpm : ((-1 : ℤ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hD0 : D.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hDdeg (by rw [hDc]; exact hpm)
  have hne : D ≠ 0 := by
    intro h; rw [h, coeff_zero] at hDc; exact hpm hDc.symm
  have e : hp X D = 3 * X ^ 3 * D ^ 3
      + (-14 + (1 + X) * (20 * D - 15 * X * D ^ 2) + 3 * X ^ 2 * D ^ 3) := by
    unfold hp; ring
  have h3ne : (3 : ℤ[X]) ≠ 0 := by
    intro h3; have := congrArg (fun p : ℤ[X] => p.coeff 0) h3; simp at this
  have hlead : (3 * X ^ 3 * D ^ 3 : ℤ[X]).natDegree = 3 * (m + 1) := by
    rw [natDegree_mul (mul_ne_zero h3ne (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ hne),
      natDegree_mul h3ne (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_pow, hD0]
    simp; ring
  rw [e, natDegree_add_eq_left_of_natDegree_lt, hlead]
  rw [hlead]
  have c1 : (-14 : ℤ[X]).natDegree ≤ 3 * m + 2 := by simp
  have c2 : (1 + X : ℤ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  have c3 : (20 * D).natDegree ≤ 2 * m + 1 := by
    have := natDegree_mul_le_of_le (by simp : (20 : ℤ[X]).natDegree ≤ 0) hDdeg
    omega
  have c4 : (15 * X * D ^ 2).natDegree ≤ 2 * m + 1 := by
    have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (by simp : (15 : ℤ[X]).natDegree ≤ 0)
      natDegree_X_le) (natDegree_pow_le_of_le 2 hDdeg)
    omega
  have c5 : (20 * D - 15 * X * D ^ 2).natDegree ≤ 2 * m + 1 := by
    have := natDegree_sub_le_of_le c3 c4
    simpa using this
  have c6 : ((1 + X) * (20 * D - 15 * X * D ^ 2)).natDegree ≤ 3 * m + 2 := by
    have := natDegree_mul_le_of_le c2 c5
    omega
  have c7 : (3 * X ^ 2 * D ^ 3).natDegree ≤ 3 * m + 2 := by
    have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (by simp : (3 : ℤ[X]).natDegree ≤ 0)
      (natDegree_X_pow_le 2)) (natDegree_pow_le_of_le 3 hDdeg)
    omega
  have c8 := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le c1 c6) c7
  omega

theorem main_aux (n : ℕ) (hn : 1 ≤ n) :
    H n = aeval (RatFunc.X ^ 2 : RatFunc ℚ) (hp (X : ℤ[X]) (DC X n).1)
      - 3 * z n + 8 * z n ^ 2 + 4 * z n ^ 3 := by
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hA : aeval ((RatFunc.X : RatFunc ℚ) ^ 2) (hp (X : ℤ[X]) (DC X n).1)
      = hp ((RatFunc.X : RatFunc ℚ) ^ 2) (DC ((RatFunc.X : RatFunc ℚ) ^ 2) n).1 := by
    have := (DC_aeval ((RatFunc.X : RatFunc ℚ) ^ 2) n).1
    have a14 : aeval ((RatFunc.X : RatFunc ℚ) ^ 2) (14 : ℤ[X]) = 14 := map_ofNat _ 14
    have a20 : aeval ((RatFunc.X : RatFunc ℚ) ^ 2) (20 : ℤ[X]) = 20 := map_ofNat _ 20
    have a15 : aeval ((RatFunc.X : RatFunc ℚ) ^ 2) (15 : ℤ[X]) = 15 := map_ofNat _ 15
    have a3 : aeval ((RatFunc.X : RatFunc ℚ) ^ 2) (3 : ℤ[X]) = 3 := map_ofNat _ 3
    simp [hp, this, a14, a20, a15, a3]
  rw [hA]
  have hd := d_ne_zero n hn
  have hk := (key n).1
  have hden : (1 - (-1) ^ n * Sx (2 * (n : ℤ))) / RatFunc.X ^ 2
      = (DC ((RatFunc.X : RatFunc ℚ) ^ 2) n).1 := by
    rw [div_eq_iff (pow_ne_zero 2 hx), ← hk]; ring
  have hz : z n = 1 - RatFunc.X ^ 2 * (DC ((RatFunc.X : RatFunc ℚ) ^ 2) n).1 := by
    rw [z, hk]; ring
  have hid := ident_DC ((RatFunc.X : RatFunc ℚ) ^ 2) n
  unfold H
  rw [sum_eq, hden, hz, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination hid

theorem eval_aux (n : ℕ) : (hp (X : ℤ[X]) (DC X n).1).eval (-1) = -14 := by
  simp [hp]

end OMA.Aux_oeis_a220672

open OMA.S_oeis_a220672 in
theorem OMA.solution : type_of% @OMA.S_oeis_a220672.main := by
  intro n hn
  exact ⟨_, OMA.Aux_oeis_a220672.deg_h n hn, OMA.Aux_oeis_a220672.main_aux n hn,
    OMA.Aux_oeis_a220672.eval_aux n⟩

-- The statement statements/oeis-a220672.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
