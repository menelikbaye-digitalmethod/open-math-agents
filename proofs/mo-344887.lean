import OMAStatements.S_mo_344887

/-!
Proof of MathOverflow 344887 (`OMA.S_mo_344887.main`).

We express `S k n m` via the generating identity
  `sum_{k=1}^{n-1} S(k, n, m) Z^k = (n! / (m+1)!) * U_m(Z) * [W^n] (L_tilde(W, Z))^{m+1} (mod Z^n)`
where `U_m(Z) = (1 - Z)^{m+1} sum_{r>=1} r^m Z^r` is the Eulerian polynomial (strictly positive
coefficients on `Z^1, ..., Z^m`), and `L_tilde(W, Z) = sum_{s>=1} ((1 + Z + ... + Z^{s-1})/s) W^s`
yields non-negative coefficients everywhere and strictly positive coefficients on `Z^0, ..., Z^{n-m-1}`.
-/

namespace OMA.S_mo_344887.Proof

open Polynomial Finset

/-! ### Part 1: Rising and falling factorials and `Nat.stirlingFirst` -/

noncomputable def risingPoly (a : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.range a, (X + C (r : ℚ))

noncomputable def fallingPoly (a : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.range a, (X - C (r : ℚ))

lemma risingPoly_zero : risingPoly 0 = 1 := by
  simp [risingPoly]

lemma risingPoly_succ (a : ℕ) :
    risingPoly (a + 1) = risingPoly a * (X + C (a : ℚ)) := by
  simp [risingPoly, Finset.prod_range_succ]

lemma fallingPoly_zero : fallingPoly 0 = 1 := by
  simp [fallingPoly]

lemma fallingPoly_succ (a : ℕ) :
    fallingPoly (a + 1) = fallingPoly a * (X - C (a : ℚ)) := by
  simp [fallingPoly, Finset.prod_range_succ]

lemma risingPoly_coeff (a b : ℕ) :
    (risingPoly a).coeff b = (Nat.stirlingFirst a b : ℚ) := by
  induction a generalizing b with
  | zero =>
    rw [risingPoly_zero]
    cases b with
    | zero => simp
    | succ b => simp [coeff_one]
  | succ a ih =>
    rw [risingPoly_succ]
    cases b with
    | zero =>
      simp only [mul_coeff_zero, coeff_add, coeff_X_zero, coeff_C_zero, zero_add, ih]
      cases a with
      | zero => simp
      | succ a => simp [Nat.stirlingFirst_succ_zero]
    | succ b =>
      rw [mul_add, coeff_add, coeff_mul_X, coeff_mul_C, ih b, ih (b + 1)]
      rw [Nat.stirlingFirst_succ_succ]
      push_cast
      ring

lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : Polynomial R) (b : ℕ) :
    (p.comp (-X)).coeff b = (-1 : R) ^ b * p.coeff b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq]
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [show (-X : Polynomial R) = C (-1 : R) * X by rw [map_neg, map_one, neg_one_mul]]
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

lemma risingPoly_comp_neg_X (a : ℕ) :
    (risingPoly a).comp (-X) = (-1 : Polynomial ℚ) ^ a * fallingPoly a := by
  induction a with
  | zero => simp [risingPoly_zero, fallingPoly_zero]
  | succ a ih =>
    rw [risingPoly_succ, mul_comp, ih, fallingPoly_succ]
    simp only [add_comp, X_comp, C_comp]
    rw [show (-X + C (a : ℚ) : Polynomial ℚ) = (-1) * (X - C (a : ℚ)) by ring]
    rw [pow_succ]
    ring

lemma fallingPoly_coeff (a b : ℕ) :
    (fallingPoly a).coeff b = (-1 : ℚ) ^ (a + b) * (Nat.stirlingFirst a b : ℚ) := by
  have h1 := congr_arg (fun p : Polynomial ℚ => p.coeff b) (risingPoly_comp_neg_X a)
  rw [coeff_comp_neg_X, risingPoly_coeff] at h1
  have h2 : ((-1 : Polynomial ℚ) ^ a * fallingPoly a).coeff b =
      (-1 : ℚ) ^ a * (fallingPoly a).coeff b := by
    rw [show (-1 : Polynomial ℚ) ^ a = C ((-1 : ℚ) ^ a) by rw [map_pow, map_neg, map_one]]
    rw [coeff_C_mul]
  rw [h2] at h1
  have h3 := congr_arg (fun x : ℚ => (-1 : ℚ) ^ a * x) h1
  have hpow : (-1 : ℚ) ^ a * ((-1 : ℚ) ^ a * (fallingPoly a).coeff b) = (fallingPoly a).coeff b := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow] at h3
  rw [← h3, pow_add]
  ring

lemma risingPoly_coeff_eq_zero_of_lt {a b : ℕ} (h : a < b) :
    (risingPoly a).coeff b = 0 := by
  rw [risingPoly_coeff, Nat.stirlingFirst_eq_zero_of_lt h, Nat.cast_zero]

lemma fallingPoly_coeff_eq_zero_of_lt {a b : ℕ} (h : a < b) :
    (fallingPoly a).coeff b = 0 := by
  rw [fallingPoly_coeff, Nat.stirlingFirst_eq_zero_of_lt h, Nat.cast_zero, mul_zero]

lemma inner_sum_eq_coeff (j n m : ℕ) (hjn : j ≤ n) (hm : m ≤ n - 1) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (n - m),
      (-1 : ℚ) ^ i * (st j ((j : ℤ) - i) : ℚ) *
        (st (n - j) ((m : ℤ) + 1 + i - j) : ℚ)) =
    (fallingPoly j * risingPoly (n - j)).coeff (m + 1) := by
  rw [coeff_mul]
  have hmn : m + 1 ≤ n := by omega
  let s1 := (Finset.range (n - m)).filter (fun i => i ≤ j ∧ j ≤ m + 1 + i)
  let s2 := (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter
    (fun ab : ℕ × ℕ => ab.1 ≤ j ∧ ab.2 ≤ n - j)
  have hlhs :
      (∑ i ∈ Finset.range (n - m),
        (-1 : ℚ) ^ i * (st j ((j : ℤ) - i) : ℚ) *
          (st (n - j) ((m : ℤ) + 1 + i - j) : ℚ)) =
      ∑ i ∈ s1, (-1 : ℚ) ^ i * (st j ((j : ℤ) - i) : ℚ) *
          (st (n - j) ((m : ℤ) + 1 + i - j) : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n - m))
      (fun i => i ≤ j ∧ j ≤ m + 1 + i)]
    suffices h0 : ∑ i ∈ (Finset.range (n - m)).filter (fun i => ¬ (i ≤ j ∧ j ≤ m + 1 + i)),
        (-1 : ℚ) ^ i * (st j ((j : ℤ) - i) : ℚ) *
          (st (n - j) ((m : ℤ) + 1 + i - j) : ℚ) = 0 by
      rw [h0, add_zero]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, not_and_or, not_le] at hi
    rcases hi.2 with hij | hjmi
    · have hneg : ¬ (0 ≤ (j : ℤ) - i) := by omega
      have hst : st j ((j : ℤ) - i) = 0 := if_neg hneg
      rw [hst]
      simp
    · have hneg : ¬ (0 ≤ (m : ℤ) + 1 + i - j) := by omega
      have hst : st (n - j) ((m : ℤ) + 1 + i - j) = 0 := if_neg hneg
      rw [hst]
      simp
  have hrhs :
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
        (fallingPoly j).coeff ab.1 * (risingPoly (n - j)).coeff ab.2) =
      ∑ ab ∈ s2, (fallingPoly j).coeff ab.1 * (risingPoly (n - j)).coeff ab.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal (m + 1))
      (fun ab : ℕ × ℕ => ab.1 ≤ j ∧ ab.2 ≤ n - j)]
    suffices h0 : ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).filter
        (fun ab : ℕ × ℕ => ¬ (ab.1 ≤ j ∧ ab.2 ≤ n - j)),
        (fallingPoly j).coeff ab.1 * (risingPoly (n - j)).coeff ab.2 = 0 by
      rw [h0, add_zero]
    apply Finset.sum_eq_zero
    intro ab hab
    simp only [Finset.mem_filter, not_and_or, not_le] at hab
    rcases hab.2 with h1 | h2
    · rw [fallingPoly_coeff_eq_zero_of_lt h1, zero_mul]
    · rw [risingPoly_coeff_eq_zero_of_lt h2, mul_zero]
  rw [hlhs, hrhs]
  apply Finset.sum_nbij' (fun i => (j - i, m + 1 + i - j)) (fun ab => j - ab.1)
  · intro i hi
    simp only [s1, s2, Finset.mem_filter, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at hi ⊢
    omega
  · intro ab hab
    simp only [s1, s2, Finset.mem_filter, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
    omega
  · intro i hi
    simp only [s1, Finset.mem_filter] at hi
    omega
  · intro ab hab
    simp only [s2, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab
    ext <;> omega
  · intro i hi
    simp only [s1, Finset.mem_filter] at hi
    have hij : i ≤ j := hi.2.1
    have hjmi : j ≤ m + 1 + i := hi.2.2
    have h1 : 0 ≤ (j : ℤ) - i := by omega
    have h2 : 0 ≤ (m : ℤ) + 1 + i - j := by omega
    have hto1 : ((j : ℤ) - i).toNat = j - i := by omega
    have hto2 : ((m : ℤ) + 1 + i - j).toNat = m + 1 + i - j := by omega
    simp only [st, h1, h2, ↓reduceIte, hto1, hto2, Int.cast_natCast]
    rw [fallingPoly_coeff, risingPoly_coeff]
    have hpow : (-1 : ℚ) ^ (j + (j - i)) = (-1 : ℚ) ^ i := by
      have heq : j + (j - i) = 2 * (j - i) + i := by omega
      rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow]

lemma S_cast_eq (k n m : ℕ) (hk : k ≤ n - 1) (hm : m ≤ n - 1) :
    (S k n m : ℚ) =
      ∑ j ∈ Finset.range k,
        (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((k : ℚ) - j) ^ m *
          (fallingPoly j * risingPoly (n - j)).coeff (m + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [S]
  · have hn : 1 ≤ n := by omega
    unfold S
    push_cast
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by
      rw [Finset.mem_range] at hj
      omega
    have hpull :
        (∑ i ∈ Finset.range (n - m),
          (-1 : ℚ) ^ (i + j) * (n.choose j : ℚ) * ((k : ℚ) - j) ^ m *
            (st j ((j : ℤ) - i) : ℚ) * (st (n - j) ((m : ℤ) + 1 + i - j) : ℚ)) =
        (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((k : ℚ) - j) ^ m *
          ∑ i ∈ Finset.range (n - m),
            (-1 : ℚ) ^ i * (st j ((j : ℤ) - i) : ℚ) *
              (st (n - j) ((m : ℤ) + 1 + i - j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    rw [hpull, inner_sum_eq_coeff j n m hjn hm hn]

/-! ### Part 2: Polynomial generating identity via ODE mod `W^n` -/

abbrev ZPoly := Polynomial ℚ
abbrev TZPoly := Polynomial ZPoly
abbrev WTZPoly := Polynomial TZPoly

noncomputable def Z_TZ : TZPoly := Polynomial.C Polynomial.X
noncomputable def Z_W : WTZPoly := Polynomial.C Z_TZ
noncomputable def T_W : WTZPoly := Polynomial.C Polynomial.X

noncomputable def fallingT (j : ℕ) : TZPoly := (fallingPoly j).map Polynomial.C
noncomputable def risingT (a : ℕ) : TZPoly := (risingPoly a).map Polynomial.C

lemma fallingT_zero : fallingT 0 = 1 := by
  simp [fallingT, fallingPoly_zero]

lemma fallingT_succ (j : ℕ) :
    fallingT (j + 1) = fallingT j * (Polynomial.X - Polynomial.C (Polynomial.C (j : ℚ))) := by
  simp [fallingT, fallingPoly_succ, Polynomial.map_mul, Polynomial.map_sub]

lemma risingT_zero : risingT 0 = 1 := by
  simp [risingT, risingPoly_zero]

lemma risingT_succ (a : ℕ) :
    risingT (a + 1) = risingT a * (Polynomial.X + Polynomial.C (Polynomial.C (a : ℚ))) := by
  simp [risingT, risingPoly_succ, Polynomial.map_mul, Polynomial.map_add]

noncomputable def F_term (j : ℕ) : TZPoly :=
  (-1 : TZPoly) ^ j * fallingT j * Z_TZ ^ j * Polynomial.C (Polynomial.C ((j.factorial : ℚ)⁻¹))

noncomputable def G_term (a : ℕ) : TZPoly :=
  risingT a * Polynomial.C (Polynomial.C ((a.factorial : ℚ)⁻¹))

noncomputable def F (n : ℕ) : WTZPoly :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (F_term j) * Polynomial.X ^ j

noncomputable def G (n : ℕ) : WTZPoly :=
  ∑ a ∈ Finset.range (n + 1), Polynomial.C (G_term a) * Polynomial.X ^ a

noncomputable def L_tilde_term (s : ℕ) : ZPoly :=
  (∑ a ∈ Finset.range s, (Polynomial.X : ZPoly) ^ a) * Polynomial.C ((s : ℚ)⁻¹)

noncomputable def L_tilde (n : ℕ) : Polynomial ZPoly :=
  ∑ s ∈ Finset.Icc 1 n, Polynomial.C (L_tilde_term s) * Polynomial.X ^ s

noncomputable def L_WZ (n : ℕ) : Polynomial ZPoly :=
  Polynomial.C (1 - (Polynomial.X : ZPoly)) * L_tilde n

noncomputable def L (n : ℕ) : WTZPoly :=
  (L_WZ n).map (Polynomial.C : ZPoly →+* TZPoly)

noncomputable def H (n : ℕ) : WTZPoly :=
  ∑ r ∈ Finset.range (n + 1),
    Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) * (L n) ^ r

lemma F_coeff (n j : ℕ) (hj : j ≤ n) : (F n).coeff j = F_term j := by
  unfold F
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

lemma G_coeff (n a : ℕ) (ha : a ≤ n) : (G n).coeff a = G_term a := by
  unfold G
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))

lemma F_term_zero : F_term 0 = 1 := by
  simp [F_term, fallingT_zero]

lemma G_term_zero : G_term 0 = 1 := by
  simp [G_term, risingT_zero]

lemma cancel_fac_TZ (d : ℕ) :
    ((d + 1 : ℕ) : TZPoly) * Polynomial.C (Polynomial.C (((d + 1).factorial : ℚ)⁻¹)) =
      Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹)) := by
  have hfac : ((d + 1).factorial : ℚ)⁻¹ = (((d + 1 : ℕ) : ℚ)⁻¹) * ((d.factorial : ℚ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hnat : ((d + 1 : ℕ) : TZPoly) = Polynomial.C (Polynomial.C ((d + 1 : ℕ) : ℚ)) := by
    simp
  rw [hfac, hnat, ← Polynomial.C_mul, ← Polynomial.C_mul]
  congr 2
  rw [← mul_assoc, mul_inv_cancel₀ hd1, one_mul]

lemma F_term_succ_relation (d : ℕ) :
    ((d + 1 : ℕ) : TZPoly) * F_term (d + 1) - Z_TZ * ((d : ℕ) : TZPoly) * F_term d =
      -Polynomial.X * Z_TZ * F_term d := by
  unfold F_term
  rw [fallingT_succ]
  calc
    ((d + 1 : ℕ) : TZPoly) *
        ((-1 : TZPoly) ^ (d + 1) * (fallingT d * (Polynomial.X - Polynomial.C (Polynomial.C (d : ℚ)))) *
          Z_TZ ^ (d + 1) * Polynomial.C (Polynomial.C (((d + 1).factorial : ℚ)⁻¹))) -
        Z_TZ * (d : TZPoly) *
          ((-1 : TZPoly) ^ d * fallingT d * Z_TZ ^ d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹)))
      = (-1 : TZPoly) ^ (d + 1) * fallingT d * (Polynomial.X - Polynomial.C (Polynomial.C (d : ℚ))) *
          Z_TZ ^ (d + 1) *
          (((d + 1 : ℕ) : TZPoly) * Polynomial.C (Polynomial.C (((d + 1).factorial : ℚ)⁻¹))) -
        Z_TZ * (d : TZPoly) *
          ((-1 : TZPoly) ^ d * fallingT d * Z_TZ ^ d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹))) := by
        ring
    _ = (-1 : TZPoly) ^ (d + 1) * fallingT d * (Polynomial.X - Polynomial.C (Polynomial.C (d : ℚ))) *
          Z_TZ ^ (d + 1) * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹)) -
        Z_TZ * (d : TZPoly) *
          ((-1 : TZPoly) ^ d * fallingT d * Z_TZ ^ d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹))) := by
        rw [cancel_fac_TZ]
    _ = -Polynomial.X * Z_TZ *
          ((-1 : TZPoly) ^ d * fallingT d * Z_TZ ^ d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹))) := by
        rw [pow_succ, pow_succ]
        have hnat : (d : TZPoly) = Polynomial.C (Polynomial.C (d : ℚ)) := by simp
        rw [← hnat]
        ring

lemma G_term_succ_relation (d : ℕ) :
    ((d + 1 : ℕ) : TZPoly) * G_term (d + 1) - ((d : ℕ) : TZPoly) * G_term d =
      Polynomial.X * G_term d := by
  unfold G_term
  rw [risingT_succ]
  calc
    ((d + 1 : ℕ) : TZPoly) *
        (risingT d * (Polynomial.X + Polynomial.C (Polynomial.C (d : ℚ))) *
          Polynomial.C (Polynomial.C (((d + 1).factorial : ℚ)⁻¹))) -
        (d : TZPoly) * (risingT d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹)))
      = risingT d * (Polynomial.X + Polynomial.C (Polynomial.C (d : ℚ))) *
          (((d + 1 : ℕ) : TZPoly) * Polynomial.C (Polynomial.C (((d + 1).factorial : ℚ)⁻¹))) -
        (d : TZPoly) * (risingT d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹))) := by
        ring
    _ = risingT d * (Polynomial.X + Polynomial.C (Polynomial.C (d : ℚ))) *
          Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹)) -
        (d : TZPoly) * (risingT d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹))) := by
        rw [cancel_fac_TZ]
    _ = Polynomial.X * (risingT d * Polynomial.C (Polynomial.C ((d.factorial : ℚ)⁻¹))) := by
        have hnat : (d : TZPoly) = Polynomial.C (Polynomial.C (d : ℚ)) := by simp
        rw [← hnat]
        ring

lemma F_ode (n : ℕ) :
    (Polynomial.X : WTZPoly) ^ n ∣
      ((1 - Z_W * Polynomial.X) * (F n).derivative + T_W * Z_W * F n) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have h1 : (1 - Z_W * Polynomial.X) * (F n).derivative =
      (F n).derivative - Polynomial.C Z_TZ * (Polynomial.X * (F n).derivative) := by
    simp [Z_W]; ring
  rw [coeff_add, h1, coeff_sub, coeff_C_mul]
  rw [show T_W * Z_W * F n = Polynomial.C (Polynomial.X * Z_TZ) * F n from by
    simp [T_W, Z_W, Polynomial.C_mul]]
  rw [coeff_C_mul, coeff_derivative, F_coeff n (d + 1) hd, F_coeff n d (Nat.le_of_lt hd)]
  cases d with
  | zero =>
    simp only [coeff_X_mul_zero, mul_zero, sub_zero, Nat.cast_zero, zero_add]
    have h0 := F_term_succ_relation 0
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, one_mul] at h0
    linear_combination h0
  | succ d =>
    rw [coeff_X_mul, coeff_derivative, F_coeff n (d + 1) (Nat.le_of_lt hd)]
    have h := F_term_succ_relation (d + 1)
    push_cast at h ⊢
    linear_combination h

lemma G_ode (n : ℕ) :
    (Polynomial.X : WTZPoly) ^ n ∣
      ((1 - Polynomial.X) * (G n).derivative - T_W * G n) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have h1 : (1 - Polynomial.X) * (G n).derivative =
      (G n).derivative - Polynomial.X * (G n).derivative := by ring
  rw [coeff_sub, h1, coeff_sub, coeff_derivative, G_coeff n (d + 1) hd]
  rw [show T_W * G n = Polynomial.C Polynomial.X * G n from rfl, coeff_C_mul,
    G_coeff n d (Nat.le_of_lt hd)]
  cases d with
  | zero =>
    simp only [coeff_X_mul_zero, sub_zero, Nat.cast_zero, zero_add]
    have h0 := G_term_succ_relation 0
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.cast_one, one_mul] at h0
    linear_combination h0
  | succ d =>
    rw [coeff_X_mul, coeff_derivative, G_coeff n (d + 1) (Nat.le_of_lt hd)]
    have h := G_term_succ_relation (d + 1)
    push_cast at h ⊢
    linear_combination h

lemma L_WZ_deriv (n : ℕ) :
    (L_WZ n).derivative =
      ∑ d ∈ Finset.range n, Polynomial.C (1 - (Polynomial.X : ZPoly) ^ (d + 1)) * Polynomial.X ^ d := by
  unfold L_WZ L_tilde
  rw [Finset.mul_sum]
  have hterm : ∀ s ∈ Finset.Icc 1 n,
      Polynomial.C (1 - (Polynomial.X : ZPoly)) * (Polynomial.C (L_tilde_term s) * Polynomial.X ^ s) =
      Polynomial.C ((1 - (Polynomial.X : ZPoly) ^ s) * Polynomial.C ((s : ℚ)⁻¹)) * Polynomial.X ^ s := by
    intro s _
    unfold L_tilde_term
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hgs : (1 - (Polynomial.X : ZPoly)) * ∑ a ∈ Finset.range s, (Polynomial.X : ZPoly) ^ a =
        1 - (Polynomial.X : ZPoly) ^ s := by
      linear_combination - (geom_sum_mul (Polynomial.X : ZPoly) s)
    rw [← mul_assoc, hgs]
  rw [Finset.sum_congr rfl hterm, derivative_sum]
  have hderiv : ∀ s ∈ Finset.Icc 1 n,
      (Polynomial.C ((1 - (Polynomial.X : ZPoly) ^ s) * Polynomial.C ((s : ℚ)⁻¹)) *
        Polynomial.X ^ s).derivative =
      Polynomial.C (1 - (Polynomial.X : ZPoly) ^ s) * Polynomial.X ^ (s - 1) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs0 : (s : ℚ) ≠ 0 := by positivity
    rw [derivative_C_mul_X_pow]
    congr 1
    rw [show (s : ZPoly) = Polynomial.C (s : ℚ) by simp, mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hs0, map_one, mul_one]
  rw [Finset.sum_congr rfl hderiv]
  apply Finset.sum_nbij' (fun s => s - 1) (fun d => d + 1)
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro d hd
    simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro _ _
    rfl
  · intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [Nat.sub_add_cancel hs1]

lemma L_WZ_ode (n : ℕ) :
    (Polynomial.X : Polynomial ZPoly) ^ n ∣
      ((1 - Polynomial.X) * (1 - Polynomial.C (Polynomial.X : ZPoly) * Polynomial.X) *
        (L_WZ n).derivative - Polynomial.C (1 - (Polynomial.X : ZPoly))) := by
  rw [L_WZ_deriv]
  set Z : Polynomial ZPoly := Polynomial.C (Polynomial.X : ZPoly)
  have hsplit :
      (∑ d ∈ Finset.range n, Polynomial.C (1 - (Polynomial.X : ZPoly) ^ (d + 1)) * Polynomial.X ^ d) =
      (∑ d ∈ Finset.range n, Polynomial.X ^ d) -
        Z * (∑ d ∈ Finset.range n, (Z * Polynomial.X) ^ d) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Z, map_sub, map_one, map_pow, sub_mul, one_mul, mul_pow]
    rw [pow_succ']
    ring
  rw [hsplit]
  have hg1 : (1 - (Polynomial.X : Polynomial ZPoly)) * ∑ d ∈ Finset.range n, Polynomial.X ^ d =
      1 - Polynomial.X ^ n := by
    linear_combination - (geom_sum_mul (Polynomial.X : Polynomial ZPoly) n)
  have hg2 : (1 - Z * Polynomial.X) * ∑ d ∈ Finset.range n, (Z * Polynomial.X) ^ d =
      1 - (Z * Polynomial.X) ^ n := by
    linear_combination - (geom_sum_mul (Z * Polynomial.X) n)
  have hident :
      (1 - Polynomial.X) * (1 - Z * Polynomial.X) *
        ((∑ d ∈ Finset.range n, Polynomial.X ^ d) -
          Z * ∑ d ∈ Finset.range n, (Z * Polynomial.X) ^ d) -
        Polynomial.C (1 - (Polynomial.X : ZPoly))
      = (1 - Z * Polynomial.X) * ((1 - Polynomial.X) * ∑ d ∈ Finset.range n, Polynomial.X ^ d) -
        Z * (1 - Polynomial.X) * ((1 - Z * Polynomial.X) * ∑ d ∈ Finset.range n, (Z * Polynomial.X) ^ d) -
        (1 - Z) := by
    simp only [Z, map_sub, map_one]
    ring
  rw [hident, hg1, hg2, mul_pow]
  have hfac :
      (1 - Z * Polynomial.X) * (1 - Polynomial.X ^ n) -
        Z * (1 - Polynomial.X) * (1 - Z ^ n * Polynomial.X ^ n) - (1 - Z) =
      Polynomial.X ^ n * (Z * (1 - Polynomial.X) * Z ^ n - (1 - Z * Polynomial.X)) := by
    ring
  rw [hfac]
  exact dvd_mul_right _ _

lemma L_ode (n : ℕ) :
    (Polynomial.X : WTZPoly) ^ n ∣
      ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * (L n).derivative - (1 - Z_W)) := by
  have h := map_dvd (Polynomial.mapRingHom (Polynomial.C : ZPoly →+* TZPoly)) (L_WZ_ode n)
  simpa [L, Z_W, Z_TZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.derivative_map] using h

lemma X_dvd_L_WZ (n : ℕ) : (Polynomial.X : Polynomial ZPoly) ∣ L_WZ n := by
  unfold L_WZ L_tilde
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro s hs
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hpx : (Polynomial.X : Polynomial ZPoly) ∣ (Polynomial.X : Polynomial ZPoly) ^ s := by
    simpa [pow_one] using pow_dvd_pow (Polynomial.X : Polynomial ZPoly) hs1
  exact dvd_mul_of_dvd_right hpx _

lemma X_dvd_L (n : ℕ) : (Polynomial.X : WTZPoly) ∣ L n := by
  have h2 := map_dvd (Polynomial.mapRingHom (Polynomial.C : ZPoly →+* TZPoly)) (X_dvd_L_WZ n)
  simpa [L] using h2

lemma cancel_fac_WTZ (r : ℕ) :
    Polynomial.C (Polynomial.X ^ (r + 1) * Polynomial.C (Polynomial.C (((r + 1).factorial : ℚ)⁻¹))) *
        ((r + 1 : ℕ) : WTZPoly) =
      T_W * Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) := by
  rw [show ((r + 1 : ℕ) : WTZPoly) = Polynomial.C ((r + 1 : ℕ) : TZPoly) by simp]
  rw [T_W, ← Polynomial.C_mul, ← Polynomial.C_mul]
  congr 1
  rw [pow_succ]
  calc
    Polynomial.X ^ r * Polynomial.X * Polynomial.C (Polynomial.C (((r + 1).factorial : ℚ)⁻¹)) *
        ((r + 1 : ℕ) : TZPoly)
      = Polynomial.X * (Polynomial.X ^ r *
          (((r + 1 : ℕ) : TZPoly) * Polynomial.C (Polynomial.C (((r + 1).factorial : ℚ)⁻¹)))) := by
        ring
    _ = Polynomial.X * (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) := by
        rw [cancel_fac_TZ]

lemma H_ode_aux (n : ℕ) :
    (H n).derivative =
      T_W * (L n).derivative *
        (H n - Polynomial.C (Polynomial.X ^ n * Polynomial.C (Polynomial.C ((n.factorial : ℚ)⁻¹))) *
          (L n) ^ n) := by
  unfold H
  rw [derivative_sum]
  set l := L n
  set ld := l.derivative
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) *
        l ^ r).derivative =
      if r = 0 then 0 else
        T_W * ld *
          (Polynomial.C (Polynomial.X ^ (r - 1) * Polynomial.C (Polynomial.C (((r - 1).factorial : ℚ)⁻¹))) *
            l ^ (r - 1)) := by
    intro r _
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [derivative_C_mul, derivative_pow]
      calc
        Polynomial.C (Polynomial.X ^ (r + 1) * Polynomial.C (Polynomial.C (((r + 1).factorial : ℚ)⁻¹))) *
            (((r + 1 : ℕ) : WTZPoly) * l ^ r * ld)
          = (Polynomial.C (Polynomial.X ^ (r + 1) * Polynomial.C (Polynomial.C (((r + 1).factorial : ℚ)⁻¹))) *
              ((r + 1 : ℕ) : WTZPoly)) * (l ^ r * ld) := by ring
        _ = (T_W * Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹)))) *
              (l ^ r * ld) := by rw [cancel_fac_WTZ]
        _ = T_W * ld *
              (Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) *
                l ^ r) := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rw [← Finset.mul_sum]
  congr 1
  change (∑ r ∈ Finset.range n,
      Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) * l ^ r) =
    (∑ r ∈ Finset.range (n + 1),
      Polynomial.C (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹))) * l ^ r) -
      Polynomial.C (Polynomial.X ^ n * Polynomial.C (Polynomial.C ((n.factorial : ℚ)⁻¹))) * l ^ n
  rw [Finset.sum_range_succ]
  ring

lemma H_ode (n : ℕ) :
    (Polynomial.X : WTZPoly) ^ n ∣
      ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * (H n).derivative -
        T_W * (1 - Z_W) * H n) := by
  have h1 : (Polynomial.X : WTZPoly) ^ n ∣
      ((H n).derivative - T_W * (L n).derivative * H n) := by
    rw [H_ode_aux]
    rcases X_dvd_L n with ⟨q, hq⟩
    refine ⟨-(T_W * (L n).derivative *
      Polynomial.C (Polynomial.X ^ n * Polynomial.C (Polynomial.C ((n.factorial : ℚ)⁻¹)))) *
      q ^ n, ?_⟩
    rw [hq]
    ring
  have h2 := dvd_mul_of_dvd_right h1 ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X))
  have h3 := dvd_mul_of_dvd_right (L_ode n) (T_W * H n)
  have hsum := dvd_add h2 h3
  set hd := (H n).derivative
  set ld := (L n).derivative
  set h := H n
  have hident :
      (1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * (hd - T_W * ld * h) +
        T_W * h * ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * ld - (1 - Z_W)) =
      (1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * hd - T_W * (1 - Z_W) * h := by
    ring
  rwa [hident] at hsum

lemma FG_ode (n : ℕ) :
    (Polynomial.X : WTZPoly) ^ n ∣
      ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * (F n * G n).derivative -
        T_W * (1 - Z_W) * (F n * G n)) := by
  have h1 := dvd_mul_of_dvd_right (F_ode n) ((1 - Polynomial.X) * G n)
  have h2 := dvd_mul_of_dvd_right (G_ode n) ((1 - Z_W * Polynomial.X) * F n)
  have hsum := dvd_add h1 h2
  have hdm : (F n * G n).derivative = (F n).derivative * G n + F n * (G n).derivative :=
    derivative_mul
  set f := F n
  set g := G n
  set fd := f.derivative
  set gd := g.derivative
  have hident :
      (1 - Polynomial.X) * g * ((1 - Z_W * Polynomial.X) * fd + T_W * Z_W * f) +
        (1 - Z_W * Polynomial.X) * f * ((1 - Polynomial.X) * gd - T_W * g) =
      (1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * (fd * g + f * gd) -
        T_W * (1 - Z_W) * (f * g) := by
    ring
  rw [hdm, ← hident]
  exact hsum

lemma H_coeff_zero (n : ℕ) : (H n).coeff 0 = 1 := by
  unfold H
  rw [Finset.sum_range_succ']
  simp only [coeff_add, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, mul_one]
  suffices h0 : (∑ x ∈ Finset.range n,
      (Polynomial.C (Polynomial.X ^ (x + 1) * Polynomial.C (Polynomial.C (((x + 1).factorial : ℚ)⁻¹))) *
        L n ^ (x + 1))).coeff 0 = 0 by
    rw [h0, zero_add]
    simp
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro r _
  rw [coeff_C_mul, pow_succ (L n), mul_coeff_zero]
  have hL0 : (L n).coeff 0 = 0 := by
    rw [← Polynomial.X_dvd_iff]
    exact X_dvd_L n
  rw [hL0, mul_zero, mul_zero]

lemma FG_eq_H_coeff (n : ℕ) : ∀ k ≤ n, (F n * G n).coeff k = (H n).coeff k := by
  let D : WTZPoly := F n * G n - H n
  suffices hD : ∀ k ≤ n, D.coeff k = 0 by
    intro k hk
    exact sub_eq_zero.mp (hD k hk)
  have hD_ode : (Polynomial.X : WTZPoly) ^ n ∣
      ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * D.derivative - T_W * (1 - Z_W) * D) := by
    have hsub := dvd_sub (FG_ode n) (H_ode n)
    have hds : D.derivative = (F n * G n).derivative - (H n).derivative := derivative_sub
    set fg := F n * G n
    set h := H n
    set fgd := fg.derivative
    set hd := h.derivative
    have hident :
        ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * fgd - T_W * (1 - Z_W) * fg) -
          ((1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * hd - T_W * (1 - Z_W) * h) =
        (1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * (fgd - hd) -
          T_W * (1 - Z_W) * (fg - h) := by
      ring
    rw [hds, ← hident]
    exact hsub
  rw [Polynomial.X_pow_dvd_iff] at hD_ode
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero =>
      simp only [D, coeff_sub, mul_coeff_zero, F_coeff n 0 (Nat.zero_le n),
        G_coeff n 0 (Nat.zero_le n), F_term_zero, G_term_zero, mul_one, H_coeff_zero, sub_self]
    | succ k =>
      have hklt : k < n := hk
      have hode := hD_ode k hklt
      have hDk : D.coeff k = 0 := ih k (Nat.lt_succ_self k) (Nat.le_of_lt hklt)
      have hT : (T_W * (1 - Z_W) * D).coeff k = 0 := by
        rw [show T_W * (1 - Z_W) * D = Polynomial.C (Polynomial.X * (1 - Z_TZ)) * D from by
          simp [T_W, Z_W, Polynomial.C_mul, Polynomial.C_sub]]
        rw [coeff_C_mul, hDk, mul_zero]
      rw [coeff_sub, hT, sub_zero] at hode
      have hsplit : (1 - Polynomial.X) * (1 - Z_W * Polynomial.X) * D.derivative =
          D.derivative - Polynomial.C (1 + Z_TZ) * (Polynomial.X * D.derivative) +
            Polynomial.C Z_TZ * (Polynomial.X ^ 2 * D.derivative) := by
        simp only [Z_W, map_add, map_one]
        ring
      rw [hsplit, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul] at hode
      have h1 : (Polynomial.X * D.derivative).coeff k = 0 := by
        cases k with
        | zero => simp
        | succ k' =>
          rw [coeff_X_mul, coeff_derivative, ih (k' + 1) (Nat.lt_succ_self _) (by omega), zero_mul]
      have h2 : (Polynomial.X ^ 2 * D.derivative).coeff k = 0 := by
        rcases lt_or_ge k 2 with hk2 | hk2
        · cases k with
          | zero => simp
          | succ k' =>
            have hk0 : k' = 0 := by omega
            subst hk0
            rw [coeff_X_pow_mul']
            simp
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk2
          rw [show k' + 2 = k' + 2 from rfl, coeff_X_pow_mul, coeff_derivative,
            ih (k' + 1) (by omega) (by omega), zero_mul]
      rw [h1, h2, mul_zero, mul_zero, sub_zero, add_zero, coeff_derivative] at hode
      have hne : ((k : TZPoly) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact (mul_eq_zero.mp hode).resolve_right hne

/-! ### Part 3: Extracting `[T^{m+1}] [W^n] (F * G) = [T^{m+1}] [W^n] H` -/

lemma FG_coeff_n (n : ℕ) :
    (n.factorial : TZPoly) * (F n * G n).coeff n =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : TZPoly) ^ j * (n.choose j : TZPoly) * Z_TZ ^ j *
          (fallingT j * risingT (n - j)) := by
  rw [coeff_mul, Finset.mul_sum]
  have hsum :
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (n.factorial : TZPoly) * ((F n).coeff x.1 * (G n).coeff x.2)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.factorial : TZPoly) * ((F n).coeff j * (G n).coeff (n - j)) := by
    apply Finset.sum_nbij' (fun x => x.1) (fun j => (j, n - j))
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      ext <;> omega
    · intro _ _
      rfl
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      congr 3
      omega
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [F_coeff n j hjn, G_coeff n (n - j) (Nat.sub_le n j)]
  unfold F_term G_term
  have hchoose : (n.factorial : ℚ) = (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjn
    exact_mod_cast hnat.symm
  have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
  have hnjf : ((n - j).factorial : ℚ) ≠ 0 := by positivity
  have hcoef :
      (n.factorial : TZPoly) *
        (Polynomial.C (Polynomial.C ((j.factorial : ℚ)⁻¹)) *
          Polynomial.C (Polynomial.C (((n - j).factorial : ℚ)⁻¹))) =
      (n.choose j : TZPoly) := by
    have hn : (n.factorial : TZPoly) = Polynomial.C (Polynomial.C (n.factorial : ℚ)) := by simp
    have hc : (n.choose j : TZPoly) = Polynomial.C (Polynomial.C (n.choose j : ℚ)) := by simp
    rw [hn, hc, ← map_mul (Polynomial.C : ZPoly →+* TZPoly),
      ← map_mul (Polynomial.C : ZPoly →+* TZPoly),
      ← map_mul (Polynomial.C : ℚ →+* ZPoly),
      ← map_mul (Polynomial.C : ℚ →+* ZPoly)]
    congr 2
    rw [hchoose]
    field_simp
  calc
    (n.factorial : TZPoly) *
        ((-1 : TZPoly) ^ j * fallingT j * Z_TZ ^ j * Polynomial.C (Polynomial.C ((j.factorial : ℚ)⁻¹)) *
          (risingT (n - j) * Polynomial.C (Polynomial.C (((n - j).factorial : ℚ)⁻¹))))
      = (-1 : TZPoly) ^ j * (fallingT j * risingT (n - j)) * Z_TZ ^ j *
          ((n.factorial : TZPoly) *
            (Polynomial.C (Polynomial.C ((j.factorial : ℚ)⁻¹)) *
              Polynomial.C (Polynomial.C (((n - j).factorial : ℚ)⁻¹)))) := by ring
    _ = (-1 : TZPoly) ^ j * (n.choose j : TZPoly) * Z_TZ ^ j * (fallingT j * risingT (n - j)) := by
        rw [hcoef]
        ring

lemma H_coeff_n (n : ℕ) :
    (H n).coeff n =
      ∑ r ∈ Finset.range (n + 1),
        Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹)) *
          Polynomial.C (((L_WZ n) ^ r).coeff n) := by
  unfold H
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  rw [coeff_C_mul]
  congr 1
  have hpow : (L n) ^ r = ((L_WZ n) ^ r).map (Polynomial.C : ZPoly →+* TZPoly) := by
    simp [L]
  rw [hpow, Polynomial.coeff_map]

lemma S_poly_eq_L_tilde (n m : ℕ) (hm : m ≤ n - 1) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n + 1),
      (-1 : ZPoly) ^ j * (n.choose j : ZPoly) *
        Polynomial.C ((fallingPoly j * risingPoly (n - j)).coeff (m + 1)) *
        (Polynomial.X : ZPoly) ^ j) =
    Polynomial.C ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹) *
      (1 - (Polynomial.X : ZPoly)) ^ (m + 1) * ((L_tilde n) ^ (m + 1)).coeff n := by
  have heq := congr_arg (fun p : TZPoly => ((n.factorial : TZPoly) * p).coeff (m + 1))
    (FG_eq_H_coeff n n (le_refl n))
  rw [FG_coeff_n, H_coeff_n] at heq
  have hlhs :
      (∑ j ∈ Finset.range (n + 1),
        (-1 : TZPoly) ^ j * (n.choose j : TZPoly) * Z_TZ ^ j *
          (fallingT j * risingT (n - j))).coeff (m + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ZPoly) ^ j * (n.choose j : ZPoly) *
          Polynomial.C ((fallingPoly j * risingPoly (n - j)).coeff (m + 1)) *
          (Polynomial.X : ZPoly) ^ j := by
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    have hC :
        (-1 : TZPoly) ^ j * (n.choose j : TZPoly) * Z_TZ ^ j =
        Polynomial.C ((-1 : ZPoly) ^ j * (n.choose j : ZPoly) * (Polynomial.X : ZPoly) ^ j) := by
      simp [Z_TZ, map_mul, map_pow, map_neg, map_one, map_natCast]
    have hfr : fallingT j * risingT (n - j) =
        (fallingPoly j * risingPoly (n - j)).map (Polynomial.C : ℚ →+* ZPoly) := by
      simp [fallingT, risingT, Polynomial.map_mul]
    rw [hC, coeff_C_mul, hfr, Polynomial.coeff_map]
    ring
  have hrhs :
      ((n.factorial : TZPoly) *
        ∑ r ∈ Finset.range (n + 1),
          Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹)) *
            Polynomial.C (((L_WZ n) ^ r).coeff n)).coeff (m + 1) =
      Polynomial.C ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹) *
        (1 - (Polynomial.X : ZPoly)) ^ (m + 1) * ((L_tilde n) ^ (m + 1)).coeff n := by
    rw [Finset.mul_sum, finsetSum_coeff]
    have hmn : m + 1 ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (m + 1)]
    · have hn0 : (n.factorial : TZPoly) = Polynomial.C (Polynomial.C (n.factorial : ℚ)) := by simp
      rw [hn0]
      have hterm :
          Polynomial.C (Polynomial.C (n.factorial : ℚ)) *
            (Polynomial.X ^ (m + 1) * Polynomial.C (Polynomial.C (((m + 1).factorial : ℚ)⁻¹)) *
              Polynomial.C (((L_WZ n) ^ (m + 1)).coeff n)) =
          Polynomial.C (Polynomial.C ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹) *
              ((L_WZ n) ^ (m + 1)).coeff n) * Polynomial.X ^ (m + 1) := by
        simp only [map_mul]
        ring
      rw [hterm, coeff_C_mul_X_pow, if_pos rfl]
      unfold L_WZ
      rw [mul_pow, ← Polynomial.C_pow, coeff_C_mul]
      ring
    · intro r _ hr
      have hn0 : (n.factorial : TZPoly) = Polynomial.C (Polynomial.C (n.factorial : ℚ)) := by simp
      rw [hn0]
      have hterm :
          Polynomial.C (Polynomial.C (n.factorial : ℚ)) *
            (Polynomial.X ^ r * Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹)) *
              Polynomial.C (((L_WZ n) ^ r).coeff n)) =
          Polynomial.C (Polynomial.C ((n.factorial : ℚ) * (r.factorial : ℚ)⁻¹) *
              ((L_WZ n) ^ r).coeff n) * Polynomial.X ^ r := by
        simp only [map_mul]
        ring
      rw [hterm, coeff_C_mul_X_pow, if_neg hr.symm]
    · intro habs
      exact absurd hmn habs
  rw [hlhs, hrhs] at heq
  exact heq

/-! ### Part 4: Eulerian polynomial `U_m` and positivity of `S k n m` -/

noncomputable def Q_m (n m : ℕ) : ZPoly :=
  ∑ r ∈ Finset.Icc 1 (n - 1), Polynomial.C ((r : ℚ) ^ m) * Polynomial.X ^ r

noncomputable def U_m : ℕ → ZPoly
  | 0 => Polynomial.X
  | m + 1 => (1 - Polynomial.X) * Polynomial.X * (U_m m).derivative +
      Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * U_m m

lemma U_m_succ (m : ℕ) :
    U_m (m + 1) = (1 - Polynomial.X) * Polynomial.X * (U_m m).derivative +
      Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * U_m m := rfl

lemma U_m_coeff_zero : ∀ m : ℕ, (U_m m).coeff 0 = 0
  | 0 => by simp [U_m]
  | m + 1 => by simp [U_m_succ]

lemma U_m_natDegree_le : ∀ m d : ℕ, max 1 m < d → (U_m m).coeff d = 0
  | 0, d, hd => by
    unfold U_m
    rw [coeff_X]
    split_ifs with h
    · omega
    · rfl
  | 1, d, hd => by
    have hU1 : U_m 1 = Polynomial.X := by
      rw [U_m_succ]
      unfold U_m
      simp only [derivative_X, mul_one, zero_add]
      rw [Nat.cast_one, map_one]
      ring
    rw [hU1, coeff_X]
    split_ifs with h
    · omega
    · rfl
  | m + 2, 0, _ => U_m_coeff_zero (m + 2)
  | m + 2, d + 1, hd => by
    rw [U_m_succ]
    have hsp : (1 - Polynomial.X) * Polynomial.X * (U_m (m + 1)).derivative +
        Polynomial.C ((m + 2 : ℕ) : ℚ) * Polynomial.X * U_m (m + 1) =
        Polynomial.X * (U_m (m + 1)).derivative - Polynomial.X ^ 2 * (U_m (m + 1)).derivative +
          Polynomial.C ((m + 2 : ℕ) : ℚ) * (Polynomial.X * U_m (m + 1)) := by ring
    rw [hsp, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_X_mul, coeff_derivative]
    have hd1 : max 1 (m + 1) < d + 1 := by omega
    rw [U_m_natDegree_le (m + 1) (d + 1) hd1, zero_mul, zero_sub]
    have hd2 : max 1 (m + 1) < d := by omega
    rw [U_m_natDegree_le (m + 1) d hd2, mul_zero, add_zero]
    cases d with
    | zero => omega
    | succ d =>
      rw [coeff_X_pow_mul, coeff_derivative, U_m_natDegree_le (m + 1) (d + 1) (by omega),
        zero_mul, neg_zero]

lemma U_m_coeff_nonneg : ∀ m j : ℕ, 0 ≤ (U_m m).coeff j
  | 0, j => by
    unfold U_m
    rw [coeff_X]
    split_ifs <;> norm_num
  | m + 1, 0 => by
    rw [U_m_coeff_zero]
  | m + 1, j + 1 => by
    rw [U_m_succ]
    have hsplit : (1 - Polynomial.X) * Polynomial.X * (U_m m).derivative +
        Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * U_m m =
        Polynomial.X * (U_m m).derivative - Polynomial.X * (Polynomial.X * (U_m m).derivative) +
          Polynomial.C ((m + 1 : ℕ) : ℚ) * (Polynomial.X * U_m m) := by
      ring
    rw [hsplit, coeff_add, coeff_sub, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_X_mul]
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero, sub_zero, U_m_coeff_zero, mul_zero, add_zero, coeff_derivative,
        zero_add, Nat.cast_zero, mul_one]
      exact U_m_coeff_nonneg m 1
    | succ j =>
      rw [coeff_X_mul, coeff_derivative, coeff_derivative]
      have hrec :
          (U_m m).coeff (j + 1 + 1) * (((j + 1 : ℕ) : ℚ) + 1) -
            (U_m m).coeff (j + 1) * (((j : ℕ) : ℚ) + 1) +
            ((m + 1 : ℕ) : ℚ) * (U_m m).coeff (j + 1) =
          (U_m m).coeff (j + 2) * ((j + 2 : ℕ) : ℚ) +
            ((m - j : ℤ) : ℚ) * (U_m m).coeff (j + 1) := by
        push_cast
        ring
      by_cases hjm : j ≤ m
      · rw [hrec]
        have hpos1 : (0 : ℚ) ≤ (U_m m).coeff (j + 2) := U_m_coeff_nonneg m (j + 2)
        have hpos2 : (0 : ℚ) ≤ (U_m m).coeff (j + 1) := U_m_coeff_nonneg m (j + 1)
        have hmj : (0 : ℚ) ≤ ((m - j : ℤ) : ℚ) := by
          exact_mod_cast (show (0 : ℤ) ≤ m - j by omega)
        positivity
      · have hj1 : max 1 m < j + 1 := by omega
        have hj2 : max 1 m < j + 2 := by omega
        rw [show j + 1 + 1 = j + 2 from rfl, U_m_natDegree_le m (j + 2) hj2,
          U_m_natDegree_le m (j + 1) hj1]
        norm_num

lemma U_m_coeff_pos : ∀ m j : ℕ, 1 ≤ m → 1 ≤ j → j ≤ m → 0 < (U_m m).coeff j
  | 0, _, hm, _, _ => by omega
  | 1, j, _, hj1, hj2 => by
    have hj : j = 1 := by omega
    subst hj
    simp [U_m]
  | m + 2, j, _, hj1, hj2 => by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [U_m_succ]
    have hsplit : (1 - Polynomial.X) * Polynomial.X * (U_m (m + 1)).derivative +
        Polynomial.C ((m + 2 : ℕ) : ℚ) * Polynomial.X * U_m (m + 1) =
        Polynomial.X * (U_m (m + 1)).derivative - Polynomial.X * (Polynomial.X * (U_m (m + 1)).derivative) +
          Polynomial.C ((m + 2 : ℕ) : ℚ) * (Polynomial.X * U_m (m + 1)) := by
      ring
    rw [hsplit, coeff_add, coeff_sub, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_X_mul]
    cases j' with
    | zero =>
      simp only [zero_add, coeff_X_mul_zero, sub_zero, U_m_coeff_zero, mul_zero, add_zero,
        coeff_derivative, Nat.cast_zero, mul_one]
      exact U_m_coeff_pos (m + 1) 1 (by omega) (le_refl 1) (by omega)
    | succ j' =>
      rw [coeff_X_mul, coeff_derivative, coeff_derivative]
      have hrec :
          (U_m (m + 1)).coeff (j' + 1 + 1) * (((j' + 1 : ℕ) : ℚ) + 1) -
            (U_m (m + 1)).coeff (j' + 1) * (((j' : ℕ) : ℚ) + 1) +
            ((m + 2 : ℕ) : ℚ) * (U_m (m + 1)).coeff (j' + 1) =
          (U_m (m + 1)).coeff (j' + 2) * ((j' + 2 : ℕ) : ℚ) +
            (((m + 1 : ℤ) - j') : ℚ) * (U_m (m + 1)).coeff (j' + 1) := by
        push_cast
        ring
      rw [hrec]
      have hpos1 : 0 ≤ (U_m (m + 1)).coeff (j' + 2) := U_m_coeff_nonneg (m + 1) (j' + 2)
      have hpos2 : 0 < (U_m (m + 1)).coeff (j' + 1) :=
        U_m_coeff_pos (m + 1) (j' + 1) (by omega) (by omega) (by omega)
      have hcoeff2 : (0 : ℚ) < (((m + 1 : ℤ) - j') : ℚ) := by
        exact_mod_cast (show (0 : ℤ) < (m + 1 : ℤ) - j' by omega)
      have hterm1 : 0 ≤ (U_m (m + 1)).coeff (j' + 2) * ((j' + 2 : ℕ) : ℚ) := by positivity
      have hterm2 : 0 < (((m + 1 : ℤ) - j') : ℚ) * (U_m (m + 1)).coeff (j' + 1) :=
        mul_pos hcoeff2 hpos2
      linarith

lemma Q_m_deriv (n m : ℕ) :
    Polynomial.X * (Q_m n m).derivative = Q_m n (m + 1) := by
  unfold Q_m
  rw [derivative_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [derivative_C_mul_X_pow, ← pow_succ (r : ℚ) m]
  rw [mul_left_comm, ← pow_succ' Polynomial.X (r - 1), Nat.sub_add_cancel hr1]

lemma X_pow_dvd_X_mul_deriv {p : ZPoly} {n : ℕ} (hp : Polynomial.X ^ n ∣ p) :
    Polynomial.X ^ n ∣ Polynomial.X * p.derivative := by
  rcases hp with ⟨q, rfl⟩
  rw [derivative_mul, derivative_X_pow]
  have hcn : Polynomial.C ((n : ℕ) : ℚ) = ((n : ℕ) : ZPoly) := by simp
  rw [hcn]
  have heq : Polynomial.X * ((n : ZPoly) * Polynomial.X ^ (n - 1) * q + Polynomial.X ^ n * q.derivative) =
      Polynomial.X ^ n * ((n : ZPoly) * q + Polynomial.X * q.derivative) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ']
      ring
  rw [heq]
  exact dvd_mul_right _ _

lemma Q_m_congr (n m : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X : ZPoly) ^ n ∣ ((1 - Polynomial.X) ^ (m + 1) * Q_m n m - U_m m) := by
  induction m with
  | zero =>
    unfold Q_m U_m
    simp only [zero_add, pow_one, pow_zero, C_1, one_mul]
    have hsum : (∑ r ∈ Finset.Icc 1 (n - 1), (Polynomial.X : ZPoly) ^ r) =
        Polynomial.X * ∑ d ∈ Finset.range (n - 1), Polynomial.X ^ d := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij' (fun r => r - 1) (fun d => d + 1)
      · intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr; omega
      · intro _ _; rfl
      · intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [← pow_succ', Nat.sub_add_cancel hr1]
    rw [hsum]
    have hgeom : (1 - (Polynomial.X : ZPoly)) * (Polynomial.X * ∑ d ∈ Finset.range (n - 1), Polynomial.X ^ d) -
        Polynomial.X = -Polynomial.X ^ n := by
      have hg : (1 - (Polynomial.X : ZPoly)) * ∑ d ∈ Finset.range (n - 1), Polynomial.X ^ d =
          1 - Polynomial.X ^ (n - 1) := by
        linear_combination - (geom_sum_mul (Polynomial.X : ZPoly) (n - 1))
      calc
        (1 - (Polynomial.X : ZPoly)) * (Polynomial.X * ∑ d ∈ Finset.range (n - 1), Polynomial.X ^ d) - Polynomial.X
          = Polynomial.X * ((1 - Polynomial.X) * ∑ d ∈ Finset.range (n - 1), Polynomial.X ^ d) - Polynomial.X := by ring
        _ = Polynomial.X * (1 - Polynomial.X ^ (n - 1)) - Polynomial.X := by rw [hg]
        _ = -(Polynomial.X * Polynomial.X ^ (n - 1)) := by ring
        _ = -Polynomial.X ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hgeom]
    exact dvd_neg.mpr (dvd_refl _)
  | succ m ihm =>
    have hd1 := X_pow_dvd_X_mul_deriv ihm
    have hd2 := dvd_mul_of_dvd_right hd1 (1 - Polynomial.X)
    have hident :
        (1 - Polynomial.X) * (Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * Q_m n m - U_m m).derivative) =
        (1 - Polynomial.X) ^ (m + 2) * (Polynomial.X * (Q_m n m).derivative) -
          (1 - Polynomial.X) * Polynomial.X * (U_m m).derivative -
          Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * Q_m n m) := by
      rw [derivative_sub, derivative_mul, derivative_pow]
      have hdx : (1 - (Polynomial.X : ZPoly)).derivative = -1 := by simp
      have hm1 : m + 1 - 1 = m := by omega
      rw [hdx, hm1, pow_succ (1 - Polynomial.X) (m + 1)]
      ring
    have hsub := dvd_add hd2 (dvd_mul_of_dvd_right ihm (Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X))
    rw [hident, Q_m_deriv] at hsub
    rw [U_m_succ]
    have hcomb :
        (1 - Polynomial.X) ^ (m + 2) * Q_m n (m + 1) -
          (1 - Polynomial.X) * Polynomial.X * (U_m m).derivative -
          Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * Q_m n m) +
          Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * ((1 - Polynomial.X) ^ (m + 1) * Q_m n m - U_m m) =
        (1 - Polynomial.X) ^ (m + 2) * Q_m n (m + 1) -
          ((1 - Polynomial.X) * Polynomial.X * (U_m m).derivative +
            Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X * U_m m) := by
      ring
    rwa [hcomb] at hsub

/-! ### Part 5: Non-negativity and positivity of `((L_tilde n) ^ (m + 1)).coeff n` -/

def AllNonneg (p : ZPoly) : Prop := ∀ i, 0 ≤ p.coeff i

def AllNonnegW (P : Polynomial ZPoly) : Prop := ∀ d, AllNonneg (P.coeff d)

lemma allNonneg_zero : AllNonneg 0 := fun _ => by simp
lemma allNonneg_C {q : ℚ} (hq : 0 ≤ q) : AllNonneg (Polynomial.C q) := by
  intro i
  rw [coeff_C]
  split_ifs <;> linarith
lemma allNonneg_X_pow (a : ℕ) : AllNonneg ((Polynomial.X : ZPoly) ^ a) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> norm_num
lemma allNonneg_add {p q : ZPoly} (hp : AllNonneg p) (hq : AllNonneg q) : AllNonneg (p + q) :=
  fun i => by rw [coeff_add]; exact add_nonneg (hp i) (hq i)
lemma allNonneg_mul {p q : ZPoly} (hp : AllNonneg p) (hq : AllNonneg q) : AllNonneg (p * q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)
lemma allNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ZPoly)
    (hf : ∀ x ∈ s, AllNonneg (f x)) : AllNonneg (∑ x ∈ s, f x) := by
  intro i
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun x hx => hf x hx i

lemma allNonnegW_add {P Q : Polynomial ZPoly} (hP : AllNonnegW P) (hQ : AllNonnegW Q) :
    AllNonnegW (P + Q) := fun d => allNonneg_add (hP d) (hQ d)

lemma allNonnegW_mul {P Q : Polynomial ZPoly} (hP : AllNonnegW P) (hQ : AllNonnegW Q) :
    AllNonnegW (P * Q) := by
  intro d
  rw [coeff_mul]
  exact allNonneg_sum _ _ fun x _ => allNonneg_mul (hP x.1) (hQ x.2)

lemma allNonnegW_one : AllNonnegW 1 := by
  intro d
  rw [coeff_one]
  split_ifs
  · exact allNonneg_C zero_le_one
  · exact allNonneg_zero

lemma allNonnegW_pow {P : Polynomial ZPoly} (hP : AllNonnegW P) :
    ∀ r : ℕ, AllNonnegW (P ^ r)
  | 0 => by simpa using allNonnegW_one
  | r + 1 => by rw [pow_succ]; exact allNonnegW_mul (allNonnegW_pow hP r) hP

lemma allNonnegW_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ZPoly)
    (hf : ∀ x ∈ s, AllNonnegW (f x)) : AllNonnegW (∑ x ∈ s, f x) := by
  intro d
  rw [finsetSum_coeff]
  exact allNonneg_sum _ _ fun x hx => hf x hx d

lemma L_tilde_term_nonneg (s : ℕ) : AllNonneg (L_tilde_term s) := by
  unfold L_tilde_term
  apply allNonneg_mul
  · exact allNonneg_sum _ _ fun a _ => allNonneg_X_pow a
  · exact allNonneg_C (by positivity)

lemma L_tilde_nonnegW (n : ℕ) : AllNonnegW (L_tilde n) := by
  unfold L_tilde
  apply allNonnegW_sum
  intro s _ d
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact L_tilde_term_nonneg s
  · exact allNonneg_zero

lemma L_tilde_coeff (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    (L_tilde n).coeff s = L_tilde_term s := by
  unfold L_tilde
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_Icc.mpr ⟨hs1, hsn⟩)

lemma coeff_mul_ge_of_allNonnegW {A B : Polynomial ZPoly} (hA : AllNonnegW A) (hB : AllNonnegW B)
    (d₁ d₂ a : ℕ) : (A.coeff d₁ * B.coeff d₂).coeff a ≤ ((A * B).coeff (d₁ + d₂)).coeff a := by
  rw [coeff_mul A B (d₁ + d₂), finsetSum_coeff]
  have hmem : (d₁, d₂) ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
  exact Finset.single_le_sum (fun x _ => allNonneg_mul (hA x.1) (hB x.2) a) hmem

lemma coeff_pow_ge_of_allNonnegW {P : Polynomial ZPoly} (hP : AllNonnegW P) :
    ∀ (r : ℕ) (f : Fin r → ℕ) (a : ℕ),
      (∏ i, P.coeff (f i)).coeff a ≤ ((P ^ r).coeff (∑ i, f i)).coeff a
  | 0, f, a => by simp
  | r + 1, f, a => by
    rw [pow_succ, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := coeff_pow_ge_of_allNonnegW hP r (fun i => f i.castSucc)
    have hmul :
        ((∏ i : Fin r, P.coeff (f i.castSucc)) * P.coeff (f (Fin.last r))).coeff a ≤
        ((P ^ r).coeff (∑ i : Fin r, f i.castSucc) * P.coeff (f (Fin.last r))).coeff a := by
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_le_sum
      intro xy _
      exact mul_le_mul_of_nonneg_right (ih xy.1) (hP (f (Fin.last r)) xy.2)
    have hge := coeff_mul_ge_of_allNonnegW (allNonnegW_pow hP r) hP
      (∑ i : Fin r, f i.castSucc) (f (Fin.last r)) a
    exact le_trans hmul hge

lemma L_tilde_term_one : L_tilde_term 1 = 1 := by
  simp [L_tilde_term]

lemma L_tilde_term_coeff_pos (s a : ℕ) (hs : 1 ≤ s) (ha : a < s) :
    0 < (L_tilde_term s).coeff a := by
  unfold L_tilde_term
  rw [mul_comm, coeff_C_mul, finsetSum_coeff]
  have hspos : (0 : ℚ) < (s : ℚ)⁻¹ := by positivity
  apply mul_pos hspos
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_X_pow]
    simp [hb.symm]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr ha)

lemma L_tilde_pow_coeff_pos (n m a : ℕ) (hn : 1 ≤ n) (hm : m ≤ n - 1) (ha : a ≤ n - m - 1) :
    0 < (((L_tilde n) ^ (m + 1)).coeff n).coeff a := by
  let f : Fin (m + 1) → ℕ := fun i => if i.val = 0 then n - m else 1
  have hsum : ∑ i : Fin (m + 1), f i = n := by
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  have hprod : ∏ i : Fin (m + 1), (L_tilde n).coeff (f i) = L_tilde_term (n - m) := by
    rw [Fin.prod_univ_succ]
    simp only [f, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    have h1 : (L_tilde n).coeff (n - m) = L_tilde_term (n - m) :=
      L_tilde_coeff n (n - m) (by omega) (by omega)
    have h2 : (L_tilde n).coeff 1 = L_tilde_term 1 :=
      L_tilde_coeff n 1 (le_refl 1) (by omega)
    rw [h1, h2, L_tilde_term_one, Finset.prod_const_one, mul_one]
  have hge := coeff_pow_ge_of_allNonnegW (L_tilde_nonnegW n) (m + 1) f a
  rw [hsum, hprod] at hge
  have hpos : 0 < (L_tilde_term (n - m)).coeff a :=
    L_tilde_term_coeff_pos (n - m) a (by omega) (by omega)
  exact lt_of_lt_of_le hpos hge

/-! ### Part 6: Putting everything together for `OMA.solution` -/

lemma S_eq_U_mul_L_tilde (k n m : ℕ) (hm : m ≤ n - 1) (hk : k ≤ n - 1) (hn : 1 ≤ n) :
    (S k n m : ℚ) =
      (n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹ *
        (U_m m * ((L_tilde n) ^ (m + 1)).coeff n).coeff k := by
  rw [S_cast_eq k n m hk hm]
  let P_nm : ZPoly := ∑ j ∈ Finset.range (n + 1),
    (-1 : ZPoly) ^ j * (n.choose j : ZPoly) *
      Polynomial.C ((fallingPoly j * risingPoly (n - j)).coeff (m + 1)) * (Polynomial.X : ZPoly) ^ j
  have hPQ : (Q_m n m * P_nm).coeff k =
      ∑ j ∈ Finset.range k,
        (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((k : ℚ) - j) ^ m *
          (fallingPoly j * risingPoly (n - j)).coeff (m + 1) := by
    rw [coeff_mul]
    let s := (Finset.HasAntidiagonal.antidiagonal k).filter (fun xy : ℕ × ℕ => 1 ≤ xy.1)
    have hfilt :
        (∑ xy ∈ Finset.HasAntidiagonal.antidiagonal k, (Q_m n m).coeff xy.1 * P_nm.coeff xy.2) =
        ∑ xy ∈ s, (Q_m n m).coeff xy.1 * P_nm.coeff xy.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal k)
        (fun xy : ℕ × ℕ => 1 ≤ xy.1)]
      suffices h0 : ∑ xy ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
          (fun xy : ℕ × ℕ => ¬ (1 ≤ xy.1)),
          (Q_m n m).coeff xy.1 * P_nm.coeff xy.2 = 0 by
        rw [h0, add_zero]
      apply Finset.sum_eq_zero
      intro xy hxy
      simp only [Finset.mem_filter, not_le, Nat.lt_one_iff] at hxy
      have hq0 : (Q_m n m).coeff 0 = 0 := by
        unfold Q_m
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [coeff_C_mul_X_pow, if_neg (Nat.ne_of_gt hr1).symm]
      rw [hxy.2, hq0, zero_mul]
    rw [hfilt]
    apply Finset.sum_nbij' (fun xy => xy.2) (fun j => (k - j, j))
    · intro xy hxy
      simp only [s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_range] at hxy ⊢
      omega
    · intro j hj
      simp only [s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_range] at hj ⊢
      omega
    · intro xy hxy
      simp only [s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      ext <;> omega
    · intro _ _
      rfl
    · intro xy hxy
      simp only [s, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hxy1 : 1 ≤ xy.1 := hxy.2
      have hxy1_le : xy.1 ≤ n - 1 := by omega
      have hq : (Q_m n m).coeff xy.1 = (xy.1 : ℚ) ^ m := by
        unfold Q_m
        rw [finsetSum_coeff]
        rw [Finset.sum_eq_single xy.1]
        · rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro r _ hr
          rw [coeff_C_mul_X_pow, if_neg hr.symm]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_Icc.mpr ⟨hxy1, hxy1_le⟩)
      have hxy2_le : xy.2 ≤ n := by omega
      have hp : P_nm.coeff xy.2 =
          (-1 : ℚ) ^ xy.2 * (n.choose xy.2 : ℚ) *
            (fallingPoly xy.2 * risingPoly (n - xy.2)).coeff (m + 1) := by
        simp only [P_nm, finsetSum_coeff]
        rw [Finset.sum_eq_single xy.2]
        · have hC :
              (-1 : ZPoly) ^ xy.2 * (n.choose xy.2 : ZPoly) *
                Polynomial.C ((fallingPoly xy.2 * risingPoly (n - xy.2)).coeff (m + 1)) =
              Polynomial.C ((-1 : ℚ) ^ xy.2 * (n.choose xy.2 : ℚ) *
                (fallingPoly xy.2 * risingPoly (n - xy.2)).coeff (m + 1)) := by
            simp [map_mul, map_pow, map_neg, map_one, map_natCast]
          rw [hC, coeff_C_mul_X_pow, if_pos rfl]
        · intro b _ hb
          have hC :
              (-1 : ZPoly) ^ b * (n.choose b : ZPoly) *
                Polynomial.C ((fallingPoly b * risingPoly (n - b)).coeff (m + 1)) =
              Polynomial.C ((-1 : ℚ) ^ b * (n.choose b : ℚ) *
                (fallingPoly b * risingPoly (n - b)).coeff (m + 1)) := by
            simp [map_mul, map_pow, map_neg, map_one, map_natCast]
          rw [hC, coeff_C_mul_X_pow, if_neg hb.symm]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hxy2_le))
      rw [hq, hp]
      have hkx : (xy.1 : ℚ) = (k : ℚ) - (xy.2 : ℚ) := by
        have hadd : xy.1 + xy.2 = k := hxy.1
        have : (xy.1 : ℚ) + (xy.2 : ℚ) = (k : ℚ) := by exact_mod_cast hadd
        linarith
      rw [hkx]
      ring
  rw [← hPQ]
  have hP := S_poly_eq_L_tilde n m hm hn
  have hP' : P_nm = Polynomial.C ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹) *
      (1 - (Polynomial.X : ZPoly)) ^ (m + 1) * ((L_tilde n) ^ (m + 1)).coeff n := hP
  rw [hP']
  have hcongr := dvd_mul_of_dvd_left (Q_m_congr n m hn) (((L_tilde n) ^ (m + 1)).coeff n)
  have hsub :
      (((1 - Polynomial.X) ^ (m + 1) * Q_m n m - U_m m) * ((L_tilde n) ^ (m + 1)).coeff n).coeff k = 0 := by
    rw [Polynomial.X_pow_dvd_iff] at hcongr
    exact hcongr k (by omega)
  have heq_coeff :
      ((1 - Polynomial.X) ^ (m + 1) * Q_m n m * ((L_tilde n) ^ (m + 1)).coeff n).coeff k =
      (U_m m * ((L_tilde n) ^ (m + 1)).coeff n).coeff k := by
    rw [← sub_eq_zero, ← coeff_sub, ← sub_mul]
    exact hsub
  have hrearr :
      Q_m n m * (Polynomial.C ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹) *
        (1 - Polynomial.X) ^ (m + 1) * ((L_tilde n) ^ (m + 1)).coeff n) =
      Polynomial.C ((n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹) *
        ((1 - Polynomial.X) ^ (m + 1) * Q_m n m * ((L_tilde n) ^ (m + 1)).coeff n) := by
    ring
  rw [hrearr, coeff_C_mul, heq_coeff]

end OMA.S_mo_344887.Proof

theorem OMA.solution : type_of% @OMA.S_mo_344887.main := by
  intro k n m hm1 hm2 hk1 hk2
  have hn : 1 ≤ n := by omega
  have hpos_rat : (0 : ℚ) < (OMA.S_mo_344887.S k n m : ℚ) := by
    rw [OMA.S_mo_344887.Proof.S_eq_U_mul_L_tilde k n m hm2 hk2 hn]
    have hfac : (0 : ℚ) < (n.factorial : ℚ) * ((m + 1).factorial : ℚ)⁻¹ := by positivity
    apply mul_pos hfac
    rw [Polynomial.coeff_mul]
    let j := min k m
    let a := k - j
    have hj_mem : (j, a) ∈ Finset.HasAntidiagonal.antidiagonal k := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp [j, a]
      omega
    have hj1 : 1 ≤ j := by dsimp [j]; omega
    have hjm : j ≤ m := min_le_right k m
    have ha : a ≤ n - m - 1 := by dsimp [j, a]; omega
    have hterm : 0 < (OMA.S_mo_344887.Proof.U_m m).coeff j *
        (((OMA.S_mo_344887.Proof.L_tilde n) ^ (m + 1)).coeff n).coeff a := by
      apply mul_pos
      · exact OMA.S_mo_344887.Proof.U_m_coeff_pos m j hm1 hj1 hjm
      · exact OMA.S_mo_344887.Proof.L_tilde_pow_coeff_pos n m a hn hm2 ha
    have hle :
        (OMA.S_mo_344887.Proof.U_m m).coeff j *
          (((OMA.S_mo_344887.Proof.L_tilde n) ^ (m + 1)).coeff n).coeff a ≤
        ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal k,
          (OMA.S_mo_344887.Proof.U_m m).coeff xy.1 *
            (((OMA.S_mo_344887.Proof.L_tilde n) ^ (m + 1)).coeff n).coeff xy.2 :=
      Finset.single_le_sum
        (fun xy _ => mul_nonneg (OMA.S_mo_344887.Proof.U_m_coeff_nonneg m xy.1)
          (OMA.S_mo_344887.Proof.allNonnegW_pow (OMA.S_mo_344887.Proof.L_tilde_nonnegW n) (m + 1) n xy.2))
        hj_mem
    exact lt_of_lt_of_le hterm hle
  exact_mod_cast hpos_rat
