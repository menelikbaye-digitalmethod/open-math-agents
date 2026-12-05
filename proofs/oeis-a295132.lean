import OMAStatements.S_oeis_a295132

/-!
# Proof of OEIS A295132: Sun's supercongruences for sums of squares of Motzkin numbers

For any prime p > 3, we prove:
  sum_{k=0}^{p-1} M_k^2 == (2 - 6*p) * (p / 3) (mod p^2)
  sum_{k=0}^{p-1} k * M_k^2 == (9*p - 1) * (p / 3) (mod p^2)

Following Sun (2022) and Ji-Cai Liu (2022), we combine:
1. A polynomial telescoping identity for 4 * sum_{k=0}^{n-1} (2*k+1) * M_k^2 together with
   M_p (mod p^2) and M_{p-1} (mod p) to establish sum_{k=0}^{p-1} (2*k+1) * M_k^2 == 12*p*(p/3) (mod p^2).
2. Babbage, Lehmer, Sun-Tauraso, and Pan-Sun congruences plus residue-class harmonic sums mod p.
3. The triple-sum congruence mod p and p-local rational congruences mod p^2 for Von Szily's S(i, j)
   to establish sum_{k=0}^{p-1} M_k^2 == (2 - 6*p) * (p/3) (mod p^2).
4. Combining (1) and (3) gives sum_{k=0}^{p-1} k * M_k^2 == (9*p - 1) * (p/3) (mod p^2).
-/


namespace Mod1Comb

open Finset BigOperators OMA.S_oeis_a295132

def chi3 (k : ℤ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def Hq (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)

def S (i j : ℕ) : ℤ :=
  ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) +
  2 * ∑ k ∈ Finset.Icc 1 (min i j),
    (-1 : ℤ) ^ k * ((2 * i).choose (i + k) : ℤ) * ((2 * j).choose (j + k) : ℤ)

/-! Helper lemmas on binomial coefficients and Catalan numbers -/

private lemma catalan_eq_choose_sub (j : ℕ) :
    (catalan j : ℤ) = ((2 * j).choose j : ℤ) - ((2 * j).choose (j + 1) : ℤ) := by
  have h1 : (j + 1) * catalan j = (2 * j).choose j := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact succ_mul_catalan_eq_centralBinom j
  have h2 : (2 * j).choose (j + 1) * (j + 1) = (2 * j).choose j * j := by
    have := Nat.choose_succ_right_eq (2 * j) j
    rwa [show 2 * j - j = j by omega] at this
  have h3 : ((j : ℤ) + 1) * (catalan j : ℤ) =
      ((j : ℤ) + 1) * (((2 * j).choose j : ℤ) - ((2 * j).choose (j + 1) : ℤ)) := by
    zify at h1 h2
    linarith
  exact mul_left_cancel₀ (by positivity) h3

private lemma catalan_succ_eq_choose_sub (k : ℕ) :
    (catalan (k + 1) : ℤ) = ((2 * k).choose k : ℤ) - ((2 * k).choose (k + 2) : ℤ) := by
  rcases k with _ | m
  · norm_num [catalan_one]
  · set k := m + 1
    have h1 : (k + 2) * catalan (k + 1) = (2 * k + 2).choose (k + 1) := by
      have h := succ_mul_catalan_eq_centralBinom (k + 1)
      rwa [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 2 by ring] at h
    have h2 : (k + 1) * (2 * k + 2).choose (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * k + 1) k).symm
    have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
      have h := Nat.choose_mul_succ_eq (2 * k) k
      rw [show 2 * k + 1 - k = k + 1 by omega] at h
      exact h.symm
    have hcat : ((k : ℤ) + 2) * ((k : ℤ) + 1) * (catalan (k + 1) : ℤ) =
        (4 * (k : ℤ) + 2) * ((2 * k).choose k : ℤ) := by
      zify at h1 h2 h3
      nlinarith
    have h4 : (2 * k).choose (k + 2) * (k + 2) = (2 * k).choose (k + 1) * (k - 1) := by
      have h := Nat.choose_succ_right_eq (2 * k) (k + 1)
      have hk : 2 * k - (k + 1) = k - 1 := by omega
      rwa [hk] at h
    have h5 : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
      have h := Nat.choose_succ_right_eq (2 * k) k
      have hk : 2 * k - k = k := by omega
      rwa [hk] at h
    have hsub : ((k : ℤ) + 2) * ((k : ℤ) + 1) *
        (((2 * k).choose k : ℤ) - ((2 * k).choose (k + 2) : ℤ)) =
        (4 * (k : ℤ) + 2) * ((2 * k).choose k : ℤ) := by
      have hk1 : 1 ≤ k := by omega
      zify [hk1] at h4 h5
      nlinarith
    have hne : ((k : ℤ) + 2) * ((k : ℤ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (hcat.trans hsub.symm)

/-! Part 1: Polynomial representation of Motzkin numbers -/

private lemma coeff_one_add_X_sq_pow_even (m j : ℕ) :
    ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (2 * j) = (m.choose j : ℤ) := by
  have hpow : (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ m =
      ∑ t ∈ Finset.range (m + 1),
        Polynomial.C (m.choose t : ℤ) * (Polynomial.X : Polynomial ℤ) ^ (2 * t) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ (2 * t)), Polynomial.C_eq_natCast]
  rw [hpow, Polynomial.finsetSum_coeff]
  have hterm : ∀ t ∈ Finset.range (m + 1),
      (Polynomial.C (m.choose t : ℤ) * (Polynomial.X : Polynomial ℤ) ^ (2 * t)).coeff (2 * j) =
        if t = j then (m.choose t : ℤ) else 0 := by
    intro t _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2
    · simp [h2]
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt hj]

private lemma coeff_one_add_X_sq_pow_odd (m j : ℕ) :
    ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (2 * j + 1) = 0 := by
  have hpow : (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ m =
      ∑ t ∈ Finset.range (m + 1),
        Polynomial.C (m.choose t : ℤ) * (Polynomial.X : Polynomial ℤ) ^ (2 * t) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ (2 * t)), Polynomial.C_eq_natCast]
  rw [hpow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · omega
  · simp

private lemma sum_range_even_zero (n : ℕ) (f : ℕ → ℤ) (hodd : ∀ k, f (2 * k + 1) = 0) :
    ∑ m ∈ Finset.range (n + 1), f m = ∑ j ∈ Finset.range (n / 2 + 1), f (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hrhs : ∑ j ∈ Finset.range ((n + 1) / 2 + 1), f (2 * j) =
          ∑ j ∈ Finset.range (n / 2 + 1), f (2 * j) + f (n + 1) := by
        rw [show (n + 1) / 2 + 1 = (n / 2 + 1) + 1 by omega, Finset.sum_range_succ,
          show 2 * (n / 2 + 1) = n + 1 by omega]
      rw [hrhs]
    · rw [show (n + 1) / 2 = n / 2 by omega, show n + 1 = 2 * k + 1 by omega, hodd k, add_zero]

lemma M_eq_poly_coeff (n : ℕ) :
    (M n : ℤ) =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff n -
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff (n + 2) := by
  have hsplit : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.choose k : ℤ) *
          ((Polynomial.X : Polynomial ℤ) ^ k * (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n - k)) := by
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) =
        Polynomial.X + (1 + Polynomial.X ^ 2) by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.C_eq_natCast]
    ring
  rw [hsplit, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Polynomial.C (n.choose k : ℤ) *
        ((Polynomial.X : Polynomial ℤ) ^ k * (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n - k))).coeff n -
      (Polynomial.C (n.choose k : ℤ) *
        ((Polynomial.X : Polynomial ℤ) ^ k * (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n - k))).coeff (n + 2) =
      (n.choose (n - k) : ℤ) *
        (((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n - k)).coeff (n - k) -
         ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n - k)).coeff ((n - k) + 2)) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
      if_pos hk_le, if_pos (by omega), Nat.choose_symm hk_le,
      show n + 2 - k = (n - k) + 2 by omega]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hrefl := Finset.sum_range_reflect (fun m => (n.choose m : ℤ) *
    (((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff m -
     ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (m + 2))) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hrefl]
  rw [sum_range_even_zero n _ (fun k => by
    rw [coeff_one_add_X_sq_pow_odd, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring,
      coeff_one_add_X_sq_pow_odd, sub_self, mul_zero])]
  rw [M, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, coeff_one_add_X_sq_pow_even,
    show 2 * j + 2 = 2 * (j + 1) by ring, coeff_one_add_X_sq_pow_even,
    ← catalan_eq_choose_sub j]

/-! Part 2: Alternating Catalan representation of Motzkin numbers -/

lemma M_eq_alt_catalan (n : ℕ) :
    (M n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * (catalan (k + 1) : ℤ) := by
  rw [M_eq_poly_coeff]
  have hsplit : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) *
          ((Polynomial.X : Polynomial ℤ) ^ (n - k) * (1 + Polynomial.X : Polynomial ℤ) ^ (2 * k)) := by
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) =
        (1 + Polynomial.X) ^ 2 + (-Polynomial.X) by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hsplit, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
    if_pos (by omega), if_pos (by omega),
    show n - (n - k) = k by omega, show n + 2 - (n - k) = k + 2 by omega,
    Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one_add_X_pow,
    ← mul_sub, ← catalan_succ_eq_choose_sub k]
  have hsign : (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (n + k) := by
    rw [show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
    simp
  rw [hsign]

/-! Part 3: Recurrence for Motzkin numbers -/

lemma M_zero : M 0 = 1 := by
  simp [M, catalan_zero]

lemma M_one : M 1 = 1 := by
  simp [M, catalan_zero]

private noncomputable def MP (m : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ m

private lemma MP_succ (m : ℕ) :
    MP (m + 1) = (1 + Polynomial.X + Polynomial.X ^ 2) * MP m := by
  simp [MP, pow_succ']

private lemma deriv_quad :
    Polynomial.derivative (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) = 1 + 2 * Polynomial.X := by
  rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_X, Polynomial.derivative_X_pow]
  simp only [Nat.cast_ofNat, Polynomial.C_ofNat, zero_add]
  ring

private lemma MP_coeff_mul_quad (p : Polynomial ℤ) (k : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2) * p).coeff (k + 1) =
      p.coeff (k + 1) + p.coeff k + (if k = 0 then 0 else p.coeff (k - 1)) := by
  rw [add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add]
  have h1 : (Polynomial.X * p).coeff (k + 1) = p.coeff k := Polynomial.coeff_X_mul p k
  have h2 : (Polynomial.X ^ 2 * p).coeff (k + 1) = if k = 0 then 0 else p.coeff (k - 1) := by
    rw [Polynomial.coeff_X_pow_mul']
    rcases k with _ | k'
    · simp
    · rw [if_pos (by omega), show k' + 1 + 1 - 2 = k' by omega]
      simp
  rw [h1, h2]

private lemma MP_coeff_mul_quad_add_two (p : Polynomial ℤ) (k : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2) * p).coeff (k + 2) =
      p.coeff (k + 2) + p.coeff (k + 1) + p.coeff k := by
  have h := MP_coeff_mul_quad p (k + 1)
  simpa using h

private lemma MP_deriv_id (m : ℕ) :
    (1 + Polynomial.X + Polynomial.X ^ 2) * Polynomial.derivative (MP m) =
      Polynomial.C (m : ℤ) * (1 + 2 * Polynomial.X) * MP m := by
  rcases m with _ | m
  · simp [MP]
  · have hder : Polynomial.derivative (MP (m + 1)) =
        Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + 2 * Polynomial.X) * MP m := by
      simp only [MP, Polynomial.derivative_pow, deriv_quad, Nat.add_sub_cancel]
      ring
    rw [hder]
    have hmul : (1 + Polynomial.X + Polynomial.X ^ 2) *
        (Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + 2 * Polynomial.X) * MP m) =
        Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + 2 * Polynomial.X) *
          ((1 + Polynomial.X + Polynomial.X ^ 2) * MP m) := by ring
    rw [hmul, ← MP_succ]

private lemma MP_deriv_coeff (m k : ℕ) :
    ((k : ℤ) + 2) * (MP m).coeff (k + 2) + ((k : ℤ) + 1) * (MP m).coeff (k + 1) +
        (k : ℤ) * (MP m).coeff k =
      (m : ℤ) * (MP m).coeff (k + 1) + 2 * (m : ℤ) * (MP m).coeff k := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff (k + 1)) (MP_deriv_id m)
  rw [MP_coeff_mul_quad] at h
  simp only [Polynomial.coeff_derivative] at h
  have hrhs : (Polynomial.C (m : ℤ) * (1 + 2 * Polynomial.X) * MP m).coeff (k + 1) =
      (m : ℤ) * (MP m).coeff (k + 1) + 2 * (m : ℤ) * (MP m).coeff k := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      show 2 * Polynomial.X * MP m = Polynomial.C 2 * (Polynomial.X * MP m) by
        rw [← Polynomial.C_ofNat]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    ring
  rw [hrhs] at h
  rcases k with _ | k'
  · simp only [↓reduceIte, add_zero, Nat.cast_zero, zero_mul] at h ⊢
    push_cast at h ⊢
    linarith
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at h
    push_cast at h ⊢
    linarith

private lemma M_coeff_formula (m : ℕ) :
    ((m : ℤ) + 2) * (M m : ℤ) = 2 * (MP m).coeff m + (MP m).coeff (m + 1) := by
  have h := MP_deriv_coeff m m
  have hM : (M m : ℤ) = (MP m).coeff m - (MP m).coeff (m + 2) := M_eq_poly_coeff m
  rw [hM]
  linarith

private lemma MP_coeff_succ_add_two (m : ℕ) :
    (MP (m + 1)).coeff (m + 2) = ((m : ℤ) + 1) * (M m : ℤ) := by
  have hder : Polynomial.derivative (MP (m + 1)) =
      Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + 2 * Polynomial.X) * MP m := by
    simp only [MP, Polynomial.derivative_pow, deriv_quad, Nat.add_sub_cancel]
    ring
  have h := congrArg (fun p : Polynomial ℤ => p.coeff (m + 1)) hder
  rw [Polynomial.coeff_derivative] at h
  have hrhs : (Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + 2 * Polynomial.X) * MP m).coeff (m + 1) =
      ((m : ℤ) + 1) * ((MP m).coeff (m + 1) + 2 * (MP m).coeff m) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      show 2 * Polynomial.X * MP m = Polynomial.C 2 * (Polynomial.X * MP m) by
        rw [← Polynomial.C_ofNat]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    push_cast
    ring
  rw [hrhs, add_comm ((MP m).coeff (m + 1)), ← M_coeff_formula m] at h
  have h' : ((m : ℤ) + 2) * (MP (m + 1)).coeff (m + 2) =
      ((m : ℤ) + 2) * (((m : ℤ) + 1) * (M m : ℤ)) := by
    push_cast at h ⊢
    linarith
  exact mul_left_cancel₀ (by positivity) h'

private lemma MP_coeff_succ_symm (m : ℕ) :
    (MP (m + 1)).coeff m = (MP (m + 1)).coeff (m + 2) := by
  have h := MP_deriv_coeff (m + 1) m
  have h' : ((m : ℤ) + 2) * (MP (m + 1)).coeff (m + 2) =
      ((m : ℤ) + 2) * (MP (m + 1)).coeff m := by
    push_cast at h
    linarith
  exact (mul_left_cancel₀ (by positivity) h').symm

lemma M_rec (n : ℕ) :
    ((n + 4 : ℤ)) * (M (n + 2) : ℤ) =
      (2 * (n : ℤ) + 5) * (M (n + 1) : ℤ) + 3 * ((n : ℤ) + 1) * (M n : ℤ) := by
  have h1 := M_coeff_formula (n + 2)
  have h2 := MP_coeff_succ_add_two (n + 1)
  have h3 := M_coeff_formula (n + 1)
  have h4 := MP_coeff_succ_add_two n
  have h5 := MP_coeff_succ_symm n
  have h6 : (MP (n + 2)).coeff (n + 2) =
      (MP (n + 1)).coeff (n + 2) + (MP (n + 1)).coeff (n + 1) + (MP (n + 1)).coeff n := by
    rw [MP_succ (n + 1), MP_coeff_mul_quad_add_two]
  push_cast at h1 h2 h3 h4 ⊢
  linarith

/-! Part 4: Weighted Motzkin square sum -/

private def F_M (n : ℕ) : ℤ :=
  (-4 - 20 * (n : ℤ) - 17 * (n : ℤ) ^ 2 - 4 * (n : ℤ) ^ 3) * (M n : ℤ) ^ 2 +
  (36 * (n : ℤ) + 66 * (n : ℤ) ^ 2 + 24 * (n : ℤ) ^ 3) * (M n : ℤ) * (M (n - 1) : ℤ) +
  (-45 * (n : ℤ) ^ 2 - 36 * (n : ℤ) ^ 3) * (M (n - 1) : ℤ) ^ 2 + 4

private lemma F_M_step (m : ℕ) :
    F_M (m + 2) - F_M (m + 1) = 4 * (2 * ((m + 1 : ℕ) : ℤ) + 1) * (M (m + 1) : ℤ) ^ 2 := by
  have hrec := M_rec m
  have hmul : ((m : ℤ) + 4) ^ 2 * (F_M (m + 2) - F_M (m + 1)) =
      ((m : ℤ) + 4) ^ 2 * (4 * (2 * ((m + 1 : ℕ) : ℤ) + 1) * (M (m + 1) : ℤ) ^ 2) := by
    simp only [F_M, Nat.add_sub_cancel]
    push_cast
    have hrec' : ((m : ℤ) + 4) * (M (m + 2) : ℤ) =
        (2 * (m : ℤ) + 5) * (M (m + 1) : ℤ) + 3 * ((m : ℤ) + 1) * (M m : ℤ) := hrec
    calc
      ((m : ℤ) + 4) ^ 2 *
          (((-4 - 20 * ((m : ℤ) + 2) - 17 * ((m : ℤ) + 2) ^ 2 - 4 * ((m : ℤ) + 2) ^ 3) *
              (M (m + 2) : ℤ) ^ 2 +
            (36 * ((m : ℤ) + 2) + 66 * ((m : ℤ) + 2) ^ 2 + 24 * ((m : ℤ) + 2) ^ 3) *
              (M (m + 2) : ℤ) * (M (m + 1) : ℤ) +
            (-45 * ((m : ℤ) + 2) ^ 2 - 36 * ((m : ℤ) + 2) ^ 3) * (M (m + 1) : ℤ) ^ 2 + 4) -
           ((-4 - 20 * ((m : ℤ) + 1) - 17 * ((m : ℤ) + 1) ^ 2 - 4 * ((m : ℤ) + 1) ^ 3) *
              (M (m + 1) : ℤ) ^ 2 +
            (36 * ((m : ℤ) + 1) + 66 * ((m : ℤ) + 1) ^ 2 + 24 * ((m : ℤ) + 1) ^ 3) *
              (M (m + 1) : ℤ) * (M m : ℤ) +
            (-45 * ((m : ℤ) + 1) ^ 2 - 36 * ((m : ℤ) + 1) ^ 3) * (M m : ℤ) ^ 2 + 4))
      _ = (-4 - 20 * ((m : ℤ) + 2) - 17 * ((m : ℤ) + 2) ^ 2 - 4 * ((m : ℤ) + 2) ^ 3) *
            (((m : ℤ) + 4) * (M (m + 2) : ℤ)) ^ 2 +
          (36 * ((m : ℤ) + 2) + 66 * ((m : ℤ) + 2) ^ 2 + 24 * ((m : ℤ) + 2) ^ 3) *
            ((m : ℤ) + 4) * (((m : ℤ) + 4) * (M (m + 2) : ℤ)) * (M (m + 1) : ℤ) +
          ((m : ℤ) + 4) ^ 2 *
            ((-45 * ((m : ℤ) + 2) ^ 2 - 36 * ((m : ℤ) + 2) ^ 3) * (M (m + 1) : ℤ) ^ 2 -
             ((-4 - 20 * ((m : ℤ) + 1) - 17 * ((m : ℤ) + 1) ^ 2 - 4 * ((m : ℤ) + 1) ^ 3) *
                (M (m + 1) : ℤ) ^ 2 +
              (36 * ((m : ℤ) + 1) + 66 * ((m : ℤ) + 1) ^ 2 + 24 * ((m : ℤ) + 1) ^ 3) *
                (M (m + 1) : ℤ) * (M m : ℤ) +
              (-45 * ((m : ℤ) + 1) ^ 2 - 36 * ((m : ℤ) + 1) ^ 3) * (M m : ℤ) ^ 2)) := by ring
      _ = (-4 - 20 * ((m : ℤ) + 2) - 17 * ((m : ℤ) + 2) ^ 2 - 4 * ((m : ℤ) + 2) ^ 3) *
            ((2 * (m : ℤ) + 5) * (M (m + 1) : ℤ) + 3 * ((m : ℤ) + 1) * (M m : ℤ)) ^ 2 +
          (36 * ((m : ℤ) + 2) + 66 * ((m : ℤ) + 2) ^ 2 + 24 * ((m : ℤ) + 2) ^ 3) *
            ((m : ℤ) + 4) * ((2 * (m : ℤ) + 5) * (M (m + 1) : ℤ) + 3 * ((m : ℤ) + 1) * (M m : ℤ)) *
            (M (m + 1) : ℤ) +
          ((m : ℤ) + 4) ^ 2 *
            ((-45 * ((m : ℤ) + 2) ^ 2 - 36 * ((m : ℤ) + 2) ^ 3) * (M (m + 1) : ℤ) ^ 2 -
             ((-4 - 20 * ((m : ℤ) + 1) - 17 * ((m : ℤ) + 1) ^ 2 - 4 * ((m : ℤ) + 1) ^ 3) *
                (M (m + 1) : ℤ) ^ 2 +
              (36 * ((m : ℤ) + 1) + 66 * ((m : ℤ) + 1) ^ 2 + 24 * ((m : ℤ) + 1) ^ 3) *
                (M (m + 1) : ℤ) * (M m : ℤ) +
              (-45 * ((m : ℤ) + 1) ^ 2 - 36 * ((m : ℤ) + 1) ^ 3) * (M m : ℤ) ^ 2)) := by
            rw [hrec']
      _ = ((m : ℤ) + 4) ^ 2 * (4 * (2 * ((m : ℤ) + 1) + 1) * (M (m + 1) : ℤ) ^ 2) := by ring
  exact mul_left_cancel₀ (by positivity) hmul

lemma sum_two_k_plus_one_M_sq (n : ℕ) (hn : 1 ≤ n) :
    4 * ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 =
      (-4 - 20 * (n : ℤ) - 17 * (n : ℤ) ^ 2 - 4 * (n : ℤ) ^ 3) * (M n : ℤ) ^ 2 +
      (36 * (n : ℤ) + 66 * (n : ℤ) ^ 2 + 24 * (n : ℤ) ^ 3) * (M n : ℤ) * (M (n - 1) : ℤ) +
      (-45 * (n : ℤ) ^ 2 - 36 * (n : ℤ) ^ 3) * (M (n - 1) : ℤ) ^ 2 + 4 := by
  change 4 * ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 = F_M n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    simp [F_M, M_zero, M_one]
  | succ m ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ, mul_add, ih', ← mul_assoc, ← F_M_step m]
    ring

/-! Part 5: Binomial sum product identity -/

private lemma hockey_stick_int (n m : ℕ) :
    ∑ k ∈ Finset.range n, (k.choose m : ℤ) = (n.choose (m + 1) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

private lemma riordan_choose_mul (k i j : ℕ) :
    (k.choose i : ℤ) * (k.choose j : ℤ) =
      ∑ l ∈ Finset.range (j + 1), ((i + l).choose j : ℤ) * (j.choose l : ℤ) * (k.choose (i + l) : ℤ) := by
  by_cases hki : i ≤ k
  · obtain ⟨m, hm⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    subst hm
    have hv : (i + m).choose j = ∑ l ∈ Finset.range (j + 1), i.choose (j - l) * m.choose l := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => i.choose a * m.choose b) j,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show j + 1 - 1 - l = j - l by omega, show j - (j - l) = l by omega]
    rw [hv, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 : (i + m).choose i * m.choose l = (i + m).choose (i + l) * (i + l).choose l := by
      have hc := Nat.choose_mul (n := i + m) (k := i + l) (s := i) (by omega)
      have hsym : (i + l).choose i = (i + l).choose l := by
        have hs := Nat.choose_symm (by omega : i ≤ i + l)
        rw [show i + l - i = l by omega] at hs
        exact hs.symm
      rw [show i + m - i = m by omega, show i + l - i = l by omega, hsym] at hc
      exact hc.symm
    have h2 : (i + l).choose j * j.choose l = (i + l).choose l * i.choose (j - l) := by
      have hc := Nat.choose_mul (n := i + l) (k := j) (s := l) hl_le
      rwa [show i + l - l = i by omega] at hc
    have hnat : (i + m).choose i * (i.choose (j - l) * m.choose l) =
        (i + l).choose j * j.choose l * (i + m).choose (i + l) := by
      calc
        (i + m).choose i * (i.choose (j - l) * m.choose l)
        _ = i.choose (j - l) * ((i + m).choose i * m.choose l) := by ring
        _ = i.choose (j - l) * ((i + m).choose (i + l) * (i + l).choose l) := by rw [h1]
        _ = ((i + l).choose l * i.choose (j - l)) * (i + m).choose (i + l) := by ring
        _ = (i + l).choose j * j.choose l * (i + m).choose (i + l) := by rw [← h2]
    exact_mod_cast hnat
  · have hlt : k < i := lt_of_not_ge hki
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : k < i + l), Nat.cast_zero, mul_zero]

lemma sum_choose_mul_choose (n i j : ℕ) :
    ∑ k ∈ Finset.range n, (k.choose i : ℤ) * (k.choose j : ℤ) =
      ∑ l ∈ Finset.range (j + 1), ((i + l).choose j : ℤ) * (j.choose l : ℤ) * (n.choose (i + l + 1) : ℤ) := by
  have h1 : ∑ k ∈ Finset.range n, (k.choose i : ℤ) * (k.choose j : ℤ) =
      ∑ k ∈ Finset.range n,
        ∑ l ∈ Finset.range (j + 1), ((i + l).choose j : ℤ) * (j.choose l : ℤ) * (k.choose (i + l) : ℤ) :=
    Finset.sum_congr rfl fun k _ => riordan_choose_mul k i j
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum, hockey_stick_int n (i + l)]

/-! Part 6: Partial fraction binomial identity in Q -/

private lemma descFactorial_eq_prod_sub (n j : ℕ) :
    ((n.descFactorial j : ℕ) : ℚ) = ∏ m ∈ Finset.range j, ((n : ℚ) - (m : ℚ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
    by_cases hj : j ≤ n
    · push_cast [hj]
      ring
    · have hlt : n < j := lt_of_not_ge hj
      have h0 : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [h0]

private lemma prod_Ico_add_one (i j : ℕ) :
    ∏ m ∈ Finset.range j, ((i + m + 1 : ℕ) : ℚ) = ((i + j).choose j : ℚ) * (j.factorial : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    have hchoose : (i + j + 1) * ((i + j).choose j) = (i + j + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq (i + j) j
    have hnat : (i + j).choose j * j.factorial * (i + j + 1) =
        (i + j + 1).choose (j + 1) * (j + 1).factorial := by
      rw [Nat.factorial_succ]
      calc
        (i + j).choose j * j.factorial * (i + j + 1)
        _ = ((i + j + 1) * (i + j).choose j) * j.factorial := by ring
        _ = ((i + j + 1).choose (j + 1) * (j + 1)) * j.factorial := by rw [hchoose]
        _ = (i + j + 1).choose (j + 1) * ((j + 1) * j.factorial) := by ring
    have hrat := congrArg (fun x : ℕ => (x : ℚ)) hnat
    rw [show i + (j + 1) = i + j + 1 by ring]
    push_cast at hrat ⊢
    linarith

private lemma prod_erase_sub_nat (j r : ℕ) (hr : r ≤ j) :
    ∏ m ∈ (Finset.range (j + 1)).erase r, ((m : ℚ) - (r : ℚ)) =
      (-1 : ℚ) ^ r * (r.factorial : ℚ) * ((j - r).factorial : ℚ) := by
  have hsplit : (Finset.range (j + 1)).erase r =
      Finset.range r ∪ Finset.Ico (r + 1) (j + 1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range r) (Finset.Ico (r + 1) (j + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hp1 : ∏ m ∈ Finset.range r, ((m : ℚ) - (r : ℚ)) = (-1 : ℚ) ^ r * (r.factorial : ℚ) := by
    clear hsplit hdisj hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hfac : ∏ m ∈ Finset.range (r + 1), ((m : ℚ) - ((r + 1 : ℕ) : ℚ)) =
          ((-1 : ℚ) * ((r : ℚ) + 1)) * ∏ m ∈ Finset.range r, ((m : ℚ) - (r : ℚ)) := by
        have hr0 : ∏ m ∈ Finset.range (r + 1), ((m : ℚ) - ((r + 1 : ℕ) : ℚ)) =
            ((0 : ℚ) - ((r + 1 : ℕ) : ℚ)) *
              ∏ m ∈ Finset.range r, (((m + 1 : ℕ) : ℚ) - ((r + 1 : ℕ) : ℚ)) := by
          rw [Finset.prod_range_succ']
          simp [mul_comm]
        rw [hr0]
        congr 1
        · push_cast; ring
        · refine Finset.prod_congr rfl fun m _ => ?_
          push_cast; ring
      rw [hfac, ih, Nat.factorial_succ]
      push_cast
      ring
  have hp2 : ∏ m ∈ Finset.Ico (r + 1) (j + 1), ((m : ℚ) - (r : ℚ)) = ((j - r).factorial : ℚ) := by
    have hbij : ∏ m ∈ Finset.Ico (r + 1) (j + 1), ((m : ℚ) - (r : ℚ)) =
        ∏ t ∈ Finset.range (j - r), ((t + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun m _ => m - (r + 1)) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢
        omega
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_Ico] at hm1 hm2
        omega
      · intro t ht
        simp only [Finset.mem_range] at ht
        refine ⟨t + r + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hle : r + 1 ≤ m := hm.1
        have h1 : m - (r + 1) + 1 = m - r := by omega
        rw [h1]
        push_cast [show r ≤ m by omega]
        rfl
    rw [hbij]
    clear hbij hsplit hdisj hp1 hr
    induction (j - r) with
    | zero => simp
    | succ d ihd =>
      rw [Finset.prod_range_succ, ihd, Nat.factorial_succ]
      push_cast
      ring
  rw [hp1, hp2]

lemma partial_frac_choose (i j : ℕ) :
    ∑ l ∈ Finset.range (j + 1),
      ((-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) =
      (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) := by
  let P : Polynomial ℚ :=
    ∑ l ∈ Finset.range (j + 1),
      Polynomial.C ((-1 : ℚ) ^ (j - l) * ((i + l).choose j : ℚ) * (j.choose l : ℚ)) *
        ∏ m ∈ (Finset.range (j + 1)).erase l, (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ))
  let Q : Polynomial ℚ :=
    ∏ m ∈ Finset.range j, (Polynomial.X + Polynomial.C (m : ℚ))
  have hdegXaddC : ∀ a : ℚ, (Polynomial.X + Polynomial.C a).natDegree ≤ 1 := by
    intro a
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le ?_)
    simp
  have hdegP : P.natDegree ≤ j := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le j, fun l hl => ?_⟩
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    have hprod_le : (∏ m ∈ (Finset.range (j + 1)).erase l,
        (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ))).natDegree ≤
        ∑ m ∈ (Finset.range (j + 1)).erase l,
          (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have hsum_le : ∑ m ∈ (Finset.range (j + 1)).erase l,
        (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ)).natDegree ≤
        ∑ _m ∈ (Finset.range (j + 1)).erase l, (1 : ℕ) :=
      Finset.sum_le_sum fun m _ => hdegXaddC ((i + m : ℕ) : ℚ)
    have hcard : ((Finset.range (j + 1)).erase l).card = j := by
      rw [Finset.card_erase_of_mem hl, Finset.card_range, Nat.add_sub_cancel]
    have hsum1 : ∑ _m ∈ (Finset.range (j + 1)).erase l, (1 : ℕ) = j := by
      simp [hcard]
    exact le_trans hprod_le (le_trans hsum_le (le_of_eq hsum1))
  have hdegQ : Q.natDegree ≤ j := by
    have hprod_le : (∏ m ∈ Finset.range j, (Polynomial.X + Polynomial.C (m : ℚ))).natDegree ≤
        ∑ m ∈ Finset.range j, (Polynomial.X + Polynomial.C (m : ℚ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have hsum_le : ∑ m ∈ Finset.range j, (Polynomial.X + Polynomial.C (m : ℚ)).natDegree ≤
        ∑ _m ∈ Finset.range j, (1 : ℕ) :=
      Finset.sum_le_sum fun m _ => hdegXaddC (m : ℚ)
    have hsum1 : ∑ _m ∈ Finset.range j, (1 : ℕ) = j := by simp
    exact le_trans hprod_le (le_trans hsum_le (le_of_eq hsum1))
  have hPQ_eval : ∀ r : Fin (j + 1),
      Polynomial.eval (-((i + (r : ℕ) : ℕ) : ℚ)) (P - Q) = 0 := by
    intro r
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hr_le : (r : ℕ) ≤ j := Nat.lt_succ_iff.mp r.isLt
    have hr_mem : (r : ℕ) ∈ Finset.range (j + 1) := Finset.mem_range.mpr r.isLt
    have hP : Polynomial.eval (-((i + (r : ℕ) : ℕ) : ℚ)) P =
        (-1 : ℚ) ^ (j - (r : ℕ)) * ((i + (r : ℕ)).choose j : ℚ) * (j.choose (r : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (r : ℕ) * ((r : ℕ).factorial : ℚ) * ((j - (r : ℕ)).factorial : ℚ)) := by
      simp only [P, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single (r : ℕ)]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hprod : ∏ m ∈ (Finset.range (j + 1)).erase (r : ℕ),
            Polynomial.eval (-((i + (r : ℕ) : ℕ) : ℚ))
              (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ)) =
            ∏ m ∈ (Finset.range (j + 1)).erase (r : ℕ), ((m : ℚ) - ((r : ℕ) : ℚ)) := by
          refine Finset.prod_congr rfl fun m _ => ?_
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          push_cast
          ring
        rw [hprod, prod_erase_sub_nat j (r : ℕ) hr_le]
      · intro l hl hne
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hmem : (r : ℕ) ∈ (Finset.range (j + 1)).erase l :=
          Finset.mem_erase.mpr ⟨hne.symm, hr_mem⟩
        have hzero : ∏ m ∈ (Finset.range (j + 1)).erase l,
            Polynomial.eval (-((i + (r : ℕ) : ℕ) : ℚ))
              (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ)) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        rw [hzero, mul_zero]
      · intro hnot
        exact absurd hr_mem hnot
    have hQ : Polynomial.eval (-((i + (r : ℕ) : ℕ) : ℚ)) Q =
        (-1 : ℚ) ^ j * (((i + (r : ℕ)).descFactorial j : ℕ) : ℚ) := by
      simp only [Q, Polynomial.eval_prod]
      have hprod : ∏ m ∈ Finset.range j,
          Polynomial.eval (-((i + (r : ℕ) : ℕ) : ℚ)) (Polynomial.X + Polynomial.C (m : ℚ)) =
          ∏ m ∈ Finset.range j, ((-1 : ℚ) * (((i + (r : ℕ) : ℕ) : ℚ) - (m : ℚ))) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← descFactorial_eq_prod_sub (i + (r : ℕ)) j]
    rw [hP, hQ, Nat.descFactorial_eq_factorial_mul_choose]
    have hchoose_fac : j.choose (r : ℕ) * (r : ℕ).factorial * (j - (r : ℕ)).factorial = j.factorial :=
      Nat.choose_mul_factorial_mul_factorial hr_le
    have hchoose_rat := congrArg (fun x : ℕ => (x : ℚ)) hchoose_fac
    have hsign : (-1 : ℚ) ^ (j - (r : ℕ)) * (-1 : ℚ) ^ (r : ℕ) = (-1 : ℚ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hr_le]
    push_cast at hchoose_rat ⊢
    calc
      (-1 : ℚ) ^ (j - (r : ℕ)) * ((i + (r : ℕ)).choose j : ℚ) * (j.choose (r : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (r : ℕ) * ((r : ℕ).factorial : ℚ) * ((j - (r : ℕ)).factorial : ℚ))
      _ = ((-1 : ℚ) ^ (j - (r : ℕ)) * (-1 : ℚ) ^ (r : ℕ)) * ((i + (r : ℕ)).choose j : ℚ) *
            ((j.choose (r : ℕ) : ℚ) * ((r : ℕ).factorial : ℚ) * ((j - (r : ℕ)).factorial : ℚ)) := by
          ring
      _ = (-1 : ℚ) ^ j * ((i + (r : ℕ)).choose j : ℚ) * (j.factorial : ℚ) := by
          rw [hsign, hchoose_rat]
      _ = (-1 : ℚ) ^ j * ((j.factorial : ℚ) * ((i + (r : ℕ)).choose j : ℚ)) := by ring
  have hinj : Function.Injective (fun r : Fin (j + 1) => -((i + (r : ℕ) : ℕ) : ℚ)) := by
    intro r1 r2 heq
    have h1 : (r1 : ℕ) = (r2 : ℕ) := by
      have heq' : ((i + (r1 : ℕ) : ℕ) : ℚ) = ((i + (r2 : ℕ) : ℕ) : ℚ) := neg_inj.mp heq
      exact_mod_cast Nat.add_left_cancel (by exact_mod_cast heq')
    exact Fin.ext h1
  have hdegPQ : (P - Q).natDegree < Fintype.card (Fin (j + 1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (Nat.lt_succ_iff.mpr (max_le hdegP hdegQ))
  have hPQ : P = Q :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hinj hPQ_eval hdegPQ)
  have heval1 := congrArg (Polynomial.eval (1 : ℚ)) hPQ
  let D : ℚ := ∏ m ∈ Finset.range (j + 1), ((i + m + 1 : ℕ) : ℚ)
  have hD_pos : 0 < D := Finset.prod_pos fun m _ => by positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hP1 : Polynomial.eval (1 : ℚ) P =
      ∑ l ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - l) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) *
          (D / ((i + l + 1 : ℕ) : ℚ)) := by
    simp only [P, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hprod_eq : ∏ m ∈ (Finset.range (j + 1)).erase l,
        Polynomial.eval (1 : ℚ) (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ)) =
        D / ((i + l + 1 : ℕ) : ℚ) := by
      have hm1 : ∏ m ∈ (Finset.range (j + 1)).erase l,
          Polynomial.eval (1 : ℚ) (Polynomial.X + Polynomial.C ((i + m : ℕ) : ℚ)) =
          ∏ m ∈ (Finset.range (j + 1)).erase l, ((i + m + 1 : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        push_cast
        ring
      rw [hm1]
      have hmul := Finset.mul_prod_erase (Finset.range (j + 1)) (fun m => ((i + m + 1 : ℕ) : ℚ)) hl
      have hne : ((i + l + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hne (by rw [mul_comm, hmul])
    rw [hprod_eq]
  have hQ1 : Polynomial.eval (1 : ℚ) Q = (j.factorial : ℚ) := by
    simp only [Q, Polynomial.eval_prod]
    have hprod : ∏ m ∈ Finset.range j, Polynomial.eval (1 : ℚ) (Polynomial.X + Polynomial.C (m : ℚ)) =
        ∏ m ∈ Finset.range j, ((m + 1 : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      ring
    rw [hprod]
    have hfac_prod : ∀ k : ℕ, ∏ m ∈ Finset.range k, ((m + 1 : ℕ) : ℚ) = (k.factorial : ℚ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, ihk, Nat.factorial_succ]
        push_cast
        ring
    exact hfac_prod j
  have hD_eq : D = ((i + j + 1 : ℕ) : ℚ) * (((i + j).choose j : ℚ) * (j.factorial : ℚ)) := by
    dsimp only [D]
    rw [Finset.prod_range_succ, prod_Ico_add_one i j]
    ring
  rw [hP1, hQ1] at heval1
  have hdiv : (∑ l ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ (j - l) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) / ((i + l + 1 : ℕ) : ℚ)) =
      (j.factorial : ℚ) / D := by
    have hev : (∑ l ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - l) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) / ((i + l + 1 : ℕ) : ℚ)) * D =
        (j.factorial : ℚ) := by
      rw [Finset.sum_mul, ← heval1]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    exact eq_div_of_mul_eq hD_ne hev
  have hfinal := congrArg (fun x => (-1 : ℚ) ^ (i + j) * x) hdiv
  rw [Finset.mul_sum] at hfinal
  have hlhs : ∑ l ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ (i + j) * ((-1 : ℚ) ^ (j - l) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) /
        ((i + l + 1 : ℕ) : ℚ)) =
      ∑ l ∈ Finset.range (j + 1),
        ((-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsign : (-1 : ℚ) ^ (i + j) * (-1 : ℚ) ^ (j - l) = (-1 : ℚ) ^ (i + l) := by
      rw [← pow_add, show i + j + (j - l) = (i + l) + 2 * (j - l) by omega, pow_add, pow_mul]
      simp
    calc
      (-1 : ℚ) ^ (i + j) *
          ((-1 : ℚ) ^ (j - l) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) / ((i + l + 1 : ℕ) : ℚ))
      _ = ((-1 : ℚ) ^ (i + j) * (-1 : ℚ) ^ (j - l)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) /
            ((i + l + 1 : ℕ) : ℚ) := by ring
      _ = ((-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) := by
          rw [hsign]; ring
  rw [hlhs] at hfinal
  rw [hfinal, hD_eq]
  have hfac_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hch_ne : ((i + j).choose j : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left j i)))
  have hadd_ne : ((i + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-! Part 7: Symmetrized binomial sum S(i, j) -/

lemma S_symm (i j : ℕ) : S i j = S j i := by
  simp only [S, min_comm]
  have h1 : ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) =
      ((2 * j).choose j : ℤ) * ((2 * i).choose i : ℤ) := mul_comm _ _
  have h2 : ∑ k ∈ Finset.Icc 1 (min i j),
      (-1 : ℤ) ^ k * ((2 * i).choose (i + k) : ℤ) * ((2 * j).choose (j + k) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (min i j),
        (-1 : ℤ) ^ k * ((2 * j).choose (j + k) : ℤ) * ((2 * i).choose (i + k) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]

lemma S_eq_sum_j (i j : ℕ) :
    S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) +
      2 * ∑ k ∈ Finset.Icc 1 j, (-1 : ℤ) ^ k * ((2 * i).choose (i + k) : ℤ) * ((2 * j).choose (j + k) : ℤ) := by
  simp only [S]
  congr 2
  by_cases h : i ≤ j
  · rw [min_eq_left h]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) ?_
    intro k hk hnot
    simp only [Finset.mem_Icc] at hk hnot
    have hk_gt : i < k := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i < i + k)]
    simp
  · rw [min_eq_right (le_of_not_ge h)]

lemma S_zero_right (i : ℕ) : S i 0 = ((2 * i).choose i : ℤ) := by
  simp [S]

private def c2 (i : ℕ) (k : ℤ) : ℤ :=
  if k + (i : ℤ) < 0 then 0 else ((2 * i).choose (k + (i : ℤ)).toNat : ℤ)

private def sgnZ (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

private lemma sgnZ_neg (k : ℤ) : sgnZ (-k) = sgnZ k := by
  simp only [sgnZ]
  split_ifs <;> omega

private lemma sgnZ_add_one (k : ℤ) : sgnZ (k + 1) = -sgnZ k := by
  simp only [sgnZ]
  split_ifs <;> omega

private lemma sgnZ_nat (k : ℕ) : sgnZ (k : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [sgnZ]
  | succ k ih =>
    push_cast
    rw [sgnZ_add_one, ih, pow_succ']
    ring

private lemma c2_symm (i : ℕ) (k : ℤ) : c2 i (-k) = c2 i k := by
  simp only [c2]
  split_ifs with h1 h2 h2
  · rfl
  · by_cases hk : k ≤ (i : ℤ)
    · omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i < (k + (i : ℤ)).toNat)]
      rfl
  · by_cases hk : -k ≤ (i : ℤ)
    · omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i < (-k + (i : ℤ)).toNat)]
      rfl
  · by_cases hbound : k + (i : ℤ) ≤ 2 * (i : ℤ)
    · have hsum : (-k + (i : ℤ)).toNat = 2 * i - (k + (i : ℤ)).toNat := by omega
      rw [hsum, Nat.choose_symm (by omega : (k + (i : ℤ)).toNat ≤ 2 * i)]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i < (-k + (i : ℤ)).toNat),
        Nat.choose_eq_zero_of_lt (by omega : 2 * i < (k + (i : ℤ)).toNat)]

private lemma c2_zero_of_abs_gt (i : ℕ) (k : ℤ) (hk : (i : ℤ) < |k|) : c2 i k = 0 := by
  simp only [c2]
  split_ifs with h
  · rfl
  · have hgt : (i : ℤ) < k := by
      rcases abs_cases k with ⟨_, h0⟩ | ⟨hneg, _⟩ <;> omega
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i < (k + (i : ℤ)).toNat)]
    rfl

private lemma c2_succ (i : ℕ) (k : ℤ) :
    c2 (i + 1) k = c2 i (k - 1) + 2 * c2 i k + c2 i (k + 1) := by
  simp only [c2, Nat.cast_add, Nat.cast_one]
  by_cases h0 : k + ((i : ℤ) + 1) < 0
  · have h1 : k - 1 + (i : ℤ) < 0 := by omega
    have h2 : k + (i : ℤ) < 0 := by omega
    have h3 : k + 1 + (i : ℤ) < 0 := by omega
    simp [h0, h1, h2, h3]
  · by_cases heq0 : k + ((i : ℤ) + 1) = 0
    · have h1 : k - 1 + (i : ℤ) < 0 := by omega
      have h2 : k + (i : ℤ) < 0 := by omega
      have h3 : ¬ (k + 1 + (i : ℤ) < 0) := by omega
      have ht : (k + 1 + (i : ℤ)).toNat = 0 := by omega
      have ht0 : (k + ((i : ℤ) + 1)).toNat = 0 := by omega
      simp [h0, h1, h2, h3, ht, ht0]
    · by_cases heq1 : k + ((i : ℤ) + 1) = 1
      · have h1 : k - 1 + (i : ℤ) < 0 := by omega
        have h2 : ¬ (k + (i : ℤ) < 0) := by omega
        have h3 : ¬ (k + 1 + (i : ℤ) < 0) := by omega
        have ht0 : (k + ((i : ℤ) + 1)).toNat = 1 := by omega
        have ht2 : (k + (i : ℤ)).toNat = 0 := by omega
        have ht3 : (k + 1 + (i : ℤ)).toNat = 1 := by omega
        simp [h0, h1, h2, h3, ht0, ht2, ht3, Nat.choose_one_right]
        omega
      · have hge2 : 2 ≤ k + ((i : ℤ) + 1) := by omega
        have h1 : ¬ (k - 1 + (i : ℤ) < 0) := by omega
        have h2 : ¬ (k + (i : ℤ) < 0) := by omega
        have h3 : ¬ (k + 1 + (i : ℤ) < 0) := by omega
        simp only [h0, h1, h2, h3, ↓reduceIte]
        set m := (k - 1 + (i : ℤ)).toNat
        have hm0 : (k + ((i : ℤ) + 1)).toNat = m + 2 := by omega
        have hm2 : (k + (i : ℤ)).toNat = m + 1 := by omega
        have hm3 : (k + 1 + (i : ℤ)).toNat = m + 2 := by omega
        rw [hm0, hm2, hm3, show 2 * (i + 1) = (2 * i + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * i + 1) (m + 1),
          Nat.choose_succ_succ (2 * i) m,
          Nat.choose_succ_succ (2 * i) (m + 1)]
        push_cast
        ring

private lemma S_eq_sum_Icc_Z (i j : ℕ) (N : ℕ) (hN : min i j ≤ N) :
    S i j = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i k * c2 j k := by
  have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      Finset.Icc (-(N : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc 1 (N : ℤ)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hd1 : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) ({0} ∪ Finset.Icc 1 (N : ℤ)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hk1 hk2
    omega
  have hd2 : Disjoint ({0} : Finset ℤ) (Finset.Icc 1 (N : ℤ)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hneg : ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), sgnZ k * c2 i k * c2 j k =
      ∑ k ∈ Finset.Icc 1 (N : ℤ), sgnZ k * c2 i k * c2 j k := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 _ k2 _ heq
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_Icc.mpr (by omega), neg_neg k⟩
    · intro k _
      rw [← sgnZ_neg k, ← c2_symm i k, ← c2_symm j k]
  have hpos : ∑ k ∈ Finset.Icc 1 (N : ℤ), sgnZ k * c2 i k * c2 j k =
      ∑ k ∈ Finset.Icc 1 (min i j),
        (-1 : ℤ) ^ k * ((2 * i).choose (i + k) : ℤ) * ((2 * j).choose (j + k) : ℤ) := by
    have hbij : ∑ k ∈ Finset.Icc 1 (N : ℤ), sgnZ k * c2 i k * c2 j k =
        ∑ k ∈ Finset.Icc 1 N, sgnZ (k : ℤ) * c2 i (k : ℤ) * c2 j (k : ℤ) := by
      refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨(k : ℤ), Finset.mem_Icc.mpr (by omega), Int.toNat_natCast k⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [Int.toNat_of_nonneg (by omega)]
    rw [hbij]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right hN) ?_ ?_
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
      have hgt : min i j < k := by omega
      rcases min_lt_iff.mp hgt with hlt | hlt
      · have h0 : c2 i (k : ℤ) = 0 := c2_zero_of_abs_gt i (k : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)
        rw [h0, mul_zero, zero_mul]
      · have h0 : c2 j (k : ℤ) = 0 := c2_zero_of_abs_gt j (k : ℤ) (by rw [abs_of_nonneg (by omega)]; omega)
        rw [h0, mul_zero]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [sgnZ_nat]
      simp only [c2]
      have hi0 : ¬ ((k : ℤ) + (i : ℤ) < 0) := by omega
      have hj0 : ¬ ((k : ℤ) + (j : ℤ) < 0) := by omega
      rw [if_neg hi0, if_neg hj0,
        show ((k : ℤ) + (i : ℤ)).toNat = i + k by omega,
        show ((k : ℤ) + (j : ℤ)).toNat = j + k by omega]
  have h0 : sgnZ 0 * c2 i 0 * c2 j 0 = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) := by
    simp [sgnZ, c2, show ¬ ((i : ℤ) < 0) by omega, show ¬ ((j : ℤ) < 0) by omega]
  rw [hneg, h0, hpos, S]
  ring

private lemma sum_Icc_shift_add_one (N : ℕ) (f : ℤ → ℤ) (hf1 : f (-(N : ℤ)) = 0) (hf2 : f ((N : ℤ) + 1) = 0) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (k + 1) = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k := by
  have heq : Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1) =
      insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have heq2 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      insert (-(N : ℤ)) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hbij : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (k + 1) =
      ∑ k ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1), f k := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_Icc.mpr (by omega), by ring⟩
    · intro k _; rfl
  rw [hbij, heq, Finset.sum_insert (by simp), hf2, zero_add]
  symm
  rw [heq2, Finset.sum_insert (by simp), hf1, zero_add]

lemma S_recurrence (i j : ℕ) : 4 * S i j = S (i + 1) j + S i (j + 1) := by
  set N := i + j + 3
  rw [S_eq_sum_Icc_Z i j N (by omega),
    S_eq_sum_Icc_Z (i + 1) j N (by omega),
    S_eq_sum_Icc_Z i (j + 1) N (by omega),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcomb : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (sgnZ k * c2 (i + 1) k * c2 j k + sgnZ k * c2 i k * c2 (j + 1) k) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (4 * (sgnZ k * c2 i k * c2 j k)) +
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i (k - 1) * c2 j k +
       ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i k * c2 j (k + 1)) +
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i (k + 1) * c2 j k +
       ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i k * c2 j (k - 1)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [c2_succ i k, c2_succ j k]
    ring
  rw [hcomb]
  have hvan1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i (k - 1) * c2 j k +
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i k * c2 j (k + 1) = 0 := by
    let f : ℤ → ℤ := fun k => sgnZ k * c2 i (k - 1) * c2 j k
    have hf1 : f (-(N : ℤ)) = 0 := by
      simp only [f]
      rw [c2_zero_of_abs_gt j (-(N : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega)]
      ring
    have hf2 : f ((N : ℤ) + 1) = 0 := by
      simp only [f]
      rw [c2_zero_of_abs_gt j ((N : ℤ) + 1) (by rw [abs_of_nonneg (by omega)]; omega)]
      ring
    have hshift := sum_Icc_shift_add_one N f hf1 hf2
    change ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k + _ = 0
    rw [← hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [f, add_sub_cancel_right, sgnZ_add_one]
    ring
  have hvan2 : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i (k + 1) * c2 j k +
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sgnZ k * c2 i k * c2 j (k - 1) = 0 := by
    let g : ℤ → ℤ := fun k => sgnZ k * c2 i k * c2 j (k - 1)
    have hg1 : g (-(N : ℤ)) = 0 := by
      simp only [g]
      rw [c2_zero_of_abs_gt i (-(N : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega)]
      ring
    have hg2 : g ((N : ℤ) + 1) = 0 := by
      simp only [g]
      rw [c2_zero_of_abs_gt i ((N : ℤ) + 1) (by rw [abs_of_nonneg (by omega)]; omega)]
      ring
    have hshift := sum_Icc_shift_add_one N g hg1 hg2
    change _ + ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k = 0
    rw [← hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [g, add_sub_cancel_right, sgnZ_add_one]
    ring
  rw [hvan1, hvan2, add_zero, add_zero]

lemma S_mul_choose (i j : ℕ) :
    ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) := by
  induction j generalizing i with
  | zero =>
    simp [S_zero_right]
  | succ j ih =>
    have hrec : S i (j + 1) = 4 * S i j - S (i + 1) j := by
      have h := S_recurrence i j
      linarith
    have hq : (((i + (j + 1)).choose i : ℤ) : ℚ) * (S i (j + 1) : ℚ) =
        (((2 * i).choose i : ℤ) : ℚ) * (((2 * (j + 1)).choose (j + 1) : ℤ) : ℚ) := by
      have h1 := congrArg (fun x : ℤ => (x : ℚ)) (ih i)
      have h2 := congrArg (fun x : ℤ => (x : ℚ)) (ih (i + 1))
      have hrecq := congrArg (fun x : ℤ => (x : ℚ)) hrec
      push_cast at h1 h2 hrecq ⊢
      have hc1 : ((i + j).choose i : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right i j)))
      have hc2 : ((i + 1 + j).choose (i + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right (i + 1) j)))
      have hbin_i1 : ((2 * (i + 1)).choose (i + 1) : ℚ) * ((i : ℚ) + 1) =
          2 * (2 * (i : ℚ) + 1) * ((2 * i).choose i : ℚ) := by
        have ha := Nat.add_one_mul_choose_eq (2 * i + 1) i
        have hb := Nat.choose_mul_succ_eq (2 * i) i
        rw [show 2 * i + 1 - i = i + 1 by omega] at hb
        have haz : (((2 * i + 2 : ℕ) : ℚ)) * ((2 * i + 1).choose i : ℚ) =
            ((2 * i + 2).choose (i + 1) : ℚ) * (((i + 1 : ℕ) : ℚ)) := by exact_mod_cast ha
        have hbz : ((2 * i).choose i : ℚ) * (((2 * i + 1 : ℕ) : ℚ)) =
            ((2 * i + 1).choose i : ℚ) * (((i + 1 : ℕ) : ℚ)) := by exact_mod_cast hb
        push_cast at haz hbz
        rw [show 2 * (i + 1) = 2 * i + 2 by ring]
        have hi1 : (i : ℚ) + 1 ≠ 0 := by positivity
        nlinarith
      have hbin_j1 : ((2 * (j + 1)).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
          2 * (2 * (j : ℚ) + 1) * ((2 * j).choose j : ℚ) := by
        have ha := Nat.add_one_mul_choose_eq (2 * j + 1) j
        have hb := Nat.choose_mul_succ_eq (2 * j) j
        rw [show 2 * j + 1 - j = j + 1 by omega] at hb
        have haz : (((2 * j + 2 : ℕ) : ℚ)) * ((2 * j + 1).choose j : ℚ) =
            ((2 * j + 2).choose (j + 1) : ℚ) * (((j + 1 : ℕ) : ℚ)) := by exact_mod_cast ha
        have hbz : ((2 * j).choose j : ℚ) * (((2 * j + 1 : ℕ) : ℚ)) =
            ((2 * j + 1).choose j : ℚ) * (((j + 1 : ℕ) : ℚ)) := by exact_mod_cast hb
        push_cast at haz hbz
        rw [show 2 * (j + 1) = 2 * j + 2 by ring]
        have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
        nlinarith
      have hci1 : ((i + 1 + j).choose (i + 1) : ℚ) * ((i : ℚ) + 1) =
          ((i : ℚ) + (j : ℚ) + 1) * ((i + j).choose i : ℚ) := by
        have ha := Nat.add_one_mul_choose_eq (i + j) i
        have haz : (((i + j + 1 : ℕ) : ℚ)) * ((i + j).choose i : ℚ) =
            ((i + j + 1).choose (i + 1) : ℚ) * (((i + 1 : ℕ) : ℚ)) := by exact_mod_cast ha
        push_cast at haz
        rw [show i + 1 + j = i + j + 1 by ring]
        linarith
      have hcj1 : ((i + (j + 1)).choose i : ℚ) * ((j : ℚ) + 1) =
          ((i : ℚ) + (j : ℚ) + 1) * ((i + j).choose i : ℚ) := by
        have hb := Nat.choose_mul_succ_eq (i + j) i
        rw [show i + j + 1 - i = j + 1 by omega] at hb
        have hbz : ((i + j).choose i : ℚ) * (((i + j + 1 : ℕ) : ℚ)) =
            ((i + j + 1).choose i : ℚ) * (((j + 1 : ℕ) : ℚ)) := by exact_mod_cast hb
        push_cast at hbz
        rw [show i + (j + 1) = i + j + 1 by ring]
        linarith
      have hi1_ne : (i : ℚ) + 1 ≠ 0 := by positivity
      have hj1_ne : (j : ℚ) + 1 ≠ 0 := by positivity
      have hij1_ne : (i : ℚ) + (j : ℚ) + 1 ≠ 0 := by positivity
      have hS1 : (S i j : ℚ) = ((2 * i).choose i : ℚ) * ((2 * j).choose j : ℚ) / ((i + j).choose i : ℚ) :=
        eq_div_of_mul_eq hc1 (by linarith)
      have hS2 : (S (i + 1) j : ℚ) =
          ((2 * (i + 1)).choose (i + 1) : ℚ) * ((2 * j).choose j : ℚ) / ((i + 1 + j).choose (i + 1) : ℚ) :=
        eq_div_of_mul_eq hc2 (by linarith)
      have hB1 : ((2 * (i + 1)).choose (i + 1) : ℚ) =
          2 * (2 * (i : ℚ) + 1) * ((2 * i).choose i : ℚ) / ((i : ℚ) + 1) :=
        eq_div_of_mul_eq hi1_ne hbin_i1
      have hB2 : ((2 * (j + 1)).choose (j + 1) : ℚ) =
          2 * (2 * (j : ℚ) + 1) * ((2 * j).choose j : ℚ) / ((j : ℚ) + 1) :=
        eq_div_of_mul_eq hj1_ne hbin_j1
      have hC1 : ((i + 1 + j).choose (i + 1) : ℚ) =
          ((i : ℚ) + (j : ℚ) + 1) * ((i + j).choose i : ℚ) / ((i : ℚ) + 1) :=
        eq_div_of_mul_eq hi1_ne hci1
      have hC2 : ((i + (j + 1)).choose i : ℚ) =
          ((i : ℚ) + (j : ℚ) + 1) * ((i + j).choose i : ℚ) / ((j : ℚ) + 1) :=
        eq_div_of_mul_eq hj1_ne hcj1
      rw [hrecq, hS1, hS2, hB1, hB2, hC1, hC2]
      field_simp
      ring
    exact_mod_cast hq

end Mod1Comb


namespace Mod2Lehmer

open Finset BigOperators

def chi3 (k : ℤ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def qp (p a : ℕ) : ℤ := ((a : ℤ) ^ (p - 1) - 1) / (p : ℤ)

def Hmod (p n : ℕ) : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)⁻¹

def Rmod (p r : ℕ) : ZMod p :=
  ∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 6 = r), (m : ZMod p)⁻¹

private lemma prime_gt_three_props {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ≠ 2 ∧ p ≠ 3 ∧ p % 2 = 1 ∧ (p % 6 = 1 ∨ p % 6 = 5) := by
  have hp2 : p ≠ 2 := by omega
  have hp3' : p ≠ 3 := by omega
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hnot3 : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
  have hm3 : p % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
  refine ⟨hp2, hp3', hodd, by omega⟩

private lemma zmod_ne_zero_of_lt {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk0 hkp

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_ne_zero_of_lt (p := p) (k := 2) (by decide) hp2

private lemma zmod_three_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_ne_zero_of_lt (p := p) (k := 3) (by decide) hp3

private lemma zmod_six_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (6 : ZMod p) ≠ 0 := by
  have : (6 : ZMod p) = (2 : ZMod p) * (3 : ZMod p) := by norm_num
  rw [this]
  exact mul_ne_zero (zmod_two_ne_zero (by omega)) (zmod_three_ne_zero hp3)

-- Part 1
lemma jacobiSym_three_eq_chi3 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    jacobiSym (p : ℤ) 3 = chi3 (p : ℤ) := by
  have hprops := prime_gt_three_props hp hp3
  have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [jacobiSym.mod_left]
  have hmod : (p : ℤ) % (3 : ℕ) = ((p % 3 : ℕ) : ℤ) := by norm_cast
  rw [hmod, chi3]
  have hmod_int : (p : ℤ) % 3 = ((p % 3 : ℕ) : ℤ) := by norm_cast
  rw [hmod_int]
  rcases hm3 with h | h <;> rw [h]
  · simp
  · have hj : jacobiSym ((2 : ℕ) : ℤ) 3 = -1 := by
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl,
        jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
      decide
    rw [hj]
    simp

-- Part 2
lemma babbage_choose_two_p (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2] := by
  have hsum := Nat.sum_range_choose_sq p
  have hsplit : ∑ i ∈ Finset.range (p + 1), (p.choose i) ^ 2 =
      2 + ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k) ^ 2 := by
    rw [Finset.sum_range_succ, Nat.choose_self, one_pow, add_comm]
    have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, one_pow]
    ring
  rw [← hsum, hsplit]
  push_cast
  have hdvd : (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.Icc 1 (p - 1), ((p.choose k : ℤ) ^ 2) := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    have hkp : k < p := by omega
    have hpk : (p : ℤ) ∣ (p.choose k : ℤ) := Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self hk0 hkp)
    exact pow_dvd_pow_of_dvd hpk 2
  rw [Int.modEq_iff_dvd]
  simpa using hdvd

lemma babbage_choose_two_p_sub_one (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
  have hmul : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) :=
    Nat.choose_mul_right hp.ne_zero
  have hbab := babbage_choose_two_p p hp hp3
  rw [hmul, Int.modEq_iff_dvd] at hbab
  push_cast at hbab
  have hdvd : (p : ℤ) ^ 2 ∣ 2 * (((2 * p - 1).choose (p - 1) : ℤ) - 1) := by
    have : (2 : ℤ) - 2 * ((2 * p - 1).choose (p - 1) : ℤ) =
        -(2 * (((2 * p - 1).choose (p - 1) : ℤ) - 1)) := by ring
    rw [this] at hbab
    exact dvd_neg.mp hbab
  have hcop : IsCoprime ((p : ℤ) ^ 2) 2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    norm_cast
    apply Nat.Coprime.pow_left
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [Int.modEq_iff_dvd]
  have := hcop.dvd_of_dvd_mul_left hdvd
  simpa [Int.dvd_neg] using dvd_neg.mpr this

-- Part 3
private lemma Hmod_tail_eq_neg {p n : ℕ} [Fact p.Prime] (hn : n ≤ p - 1) :
    ∑ k ∈ Finset.Icc (p - n) (p - 1), (k : ZMod p)⁻¹ = - Hmod p n := by
  have hp0 : 0 < p := (Fact.out (p := p.Prime)).pos
  rw [Hmod, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : k ≤ p := by omega
    rw [Nat.cast_sub hk_le, ZMod.natCast_self, zero_sub, inv_neg, neg_neg]

private lemma Hmod_p_sub_one_of_two_lt (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    Hmod p (p - 1) = 0 := by
  have htail := Hmod_tail_eq_neg (p := p) (n := p - 1) le_rfl
  have hp_sub : p - (p - 1) = 1 := by omega
  rw [hp_sub] at htail
  change Hmod p (p - 1) = - Hmod p (p - 1) at htail
  have h2 : (2 : ZMod p) * Hmod p (p - 1) = 0 := by
    calc
      (2 : ZMod p) * Hmod p (p - 1) = Hmod p (p - 1) + Hmod p (p - 1) := two_mul _
      _ = - Hmod p (p - 1) + Hmod p (p - 1) := by nth_rw 1 [htail]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (zmod_two_ne_zero hp2)

lemma Hmod_p_sub_one (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) : Hmod p (p - 1) = 0 :=
  Hmod_p_sub_one_of_two_lt p (by omega)

private lemma Hmod_symm_of_two_lt (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) (m : ℕ)
    (hm : m ≤ p - 1) : Hmod p (p - 1 - m) = Hmod p m := by
  have hunion : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hzero : Hmod p (p - 1) = 0 := Hmod_p_sub_one_of_two_lt p hp2
  have hsum : Hmod p (p - 1) = Hmod p m + ∑ k ∈ Finset.Icc (m + 1) (p - 1), (k : ZMod p)⁻¹ := by
    rw [Hmod, hunion, Finset.sum_union hdisj, ← Hmod]
  have htail := Hmod_tail_eq_neg (p := p) (n := p - 1 - m) (by omega)
  have hm1 : p - (p - 1 - m) = m + 1 := by omega
  rw [hm1] at htail
  rw [hzero, htail] at hsum
  have : Hmod p m - Hmod p (p - 1 - m) = 0 := by
    simpa [sub_eq_add_neg] using hsum.symm
  exact (sub_eq_zero.mp this).symm

lemma Hmod_symm (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (m : ℕ) (hm : m ≤ p - 1) :
    Hmod p (p - 1 - m) = Hmod p m :=
  Hmod_symm_of_two_lt p (by omega) m hm

private lemma Hmod_sub_eq_sum_Icc {p a b : ℕ} (hab : a ≤ b) :
    Hmod p b - Hmod p a = ∑ k ∈ Finset.Icc (a + 1) b, (k : ZMod p)⁻¹ := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [Hmod, Hmod, hunion, Finset.sum_union hdisj, add_sub_cancel_left]

-- Part 4
lemma qp_mul_p (p a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) :
    (p : ℤ) * qp p a = (a : ℤ) ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have haz : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact ha
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one haz
  have hz : (((a : ℤ) ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hflt, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  exact Int.mul_ediv_cancel' hz

lemma qp_mul (p a b : ℕ) [Fact p.Prime] (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    (qp p (a * b) : ZMod p) = (qp p a : ZMod p) + (qp p b : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hab : ¬ p ∣ a * b := fun h => (hp.dvd_mul.mp h).elim ha hb
  have hpa := qp_mul_p p a hp ha
  have hpb := qp_mul_p p b hp hb
  have hpab := qp_mul_p p (a * b) hp hab
  have hid : (p : ℤ) * qp p (a * b) =
      (p : ℤ) * (qp p a + qp p b + (p : ℤ) * qp p a * qp p b) := by
    have h1 : (a : ℤ) ^ (p - 1) = (p : ℤ) * qp p a + 1 := by linarith
    have h2 : (b : ℤ) ^ (p - 1) = (p : ℤ) * qp p b + 1 := by linarith
    calc
      (p : ℤ) * qp p (a * b) = ((a * b : ℕ) : ℤ) ^ (p - 1) - 1 := hpab
      _ = (a : ℤ) ^ (p - 1) * (b : ℤ) ^ (p - 1) - 1 := by push_cast; rw [mul_pow]
      _ = ((p : ℤ) * qp p a + 1) * ((p : ℤ) * qp p b + 1) - 1 := by rw [h1, h2]
      _ = (p : ℤ) * (qp p a + qp p b + (p : ℤ) * qp p a * qp p b) := by ring
  have hqp : qp p (a * b) = qp p a + qp p b + (p : ℤ) * qp p a * qp p b :=
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) hid
  rw [hqp]
  push_cast
  simp

private lemma prod_add_mul_modEq_sq {α : Type*} [DecidableEq α]
    (s : Finset α) (f g : α → ℤ) (p : ℤ) :
    ∏ k ∈ s, (f k + p * g k) ≡
      (∏ k ∈ s, f k) + p * ∑ k ∈ s, g k * ∏ m ∈ s.erase k, f m [ZMOD p ^ 2] := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have h1 : (f x + p * g x) * ∏ k ∈ s, (f k + p * g k) ≡
        (f x + p * g x) * ((∏ k ∈ s, f k) + p * ∑ k ∈ s, g k * ∏ m ∈ s.erase k, f m) [ZMOD p ^ 2] :=
      ih.mul_left _
    have h2 : (f x + p * g x) * ((∏ k ∈ s, f k) + p * ∑ k ∈ s, g k * ∏ m ∈ s.erase k, f m) ≡
        f x * (∏ k ∈ s, f k) +
          p * (g x * (∏ k ∈ s, f k) + f x * ∑ k ∈ s, g k * ∏ m ∈ s.erase k, f m) [ZMOD p ^ 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(g x * ∑ k ∈ s, g k * ∏ m ∈ s.erase k, f m), ?_⟩
      ring
    refine (h1.trans h2).trans ?_
    have herase : (insert x s).erase x = s := Finset.erase_insert hx
    have hsum : f x * ∑ k ∈ s, g k * ∏ m ∈ s.erase k, f m =
        ∑ k ∈ s, g k * ∏ m ∈ (insert x s).erase k, f m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkx : k ≠ x := fun h => hx (h ▸ hk)
      rw [Finset.erase_insert_of_ne hkx.symm,
        Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      ring
    rw [herase, hsum]

lemma lehmer_master (p a : ℕ) [Fact p.Prime] (ha1 : 1 ≤ a) (hap : a < p) :
    (a : ZMod p) * (qp p a : ZMod p) = - ∑ j ∈ Finset.Icc 1 (a - 1), Hmod p (j * p / a) := by
  have hp : p.Prime := Fact.out
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · have hqp : qp p 1 = 0 := by simp [qp]
    simp [hqp]
  have hp2 : 2 < p := by omega
  have ha_ndvd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) hap
  have ha_nz : (a : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) hap
  let s := Finset.Icc 1 (p - 1)
  let r : ℕ → ℤ := fun k => ((a * k) % p : ℤ)
  let q : ℕ → ℤ := fun k => ((a * k) / p : ℤ)
  have hrq : ∀ k : ℕ, (a : ℤ) * (k : ℤ) = r k + (p : ℤ) * q k := fun k => by
    dsimp [r, q]
    have h := Nat.mod_add_div (a * k) p
    zify at h
    linarith
  have hs_eq : s = Finset.Ico 1 p := by
    ext k; simp only [s, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hfac : ∏ k ∈ s, (k : ℤ) = (Nat.factorial (p - 1) : ℤ) := by
    rw [hs_eq]
    have hp_eq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp_eq]
    rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial (p - 1)]
  have hprod_left : ∏ k ∈ s, ((a : ℤ) * (k : ℤ)) =
      (a : ℤ) ^ (p - 1) * (Nat.factorial (p - 1) : ℤ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : s.card = p - 1 := by simp [s]
    rw [hcard, hfac]
  have hbij : ∏ k ∈ s, r k = (Nat.factorial (p - 1) : ℤ) := by
    rw [← hfac]
    refine Finset.prod_bij (fun k _ => (a * k) % p) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hk.1 (by omega)
      have hakz : ((a * k : ℕ) : ZMod p) ≠ 0 := by
        push_cast; exact mul_ne_zero ha_nz hkz
      rw [Ne, ZMod.natCast_eq_zero_iff] at hakz
      have hpos : 0 < (a * k) % p := Nat.pos_of_ne_zero (fun h => hakz (Nat.dvd_of_mod_eq_zero h))
      have hlt : (a * k) % p < p := Nat.mod_lt _ hp.pos
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hz : ((a * k₁ : ℕ) : ZMod p) = ((a * k₂ : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
      push_cast at hz
      have hkz : (k₁ : ZMod p) = (k₂ : ZMod p) := mul_left_cancel₀ ha_nz hz
      rw [ZMod.natCast_eq_natCast_iff] at hkz
      have h1 : k₁ % p = k₁ := Nat.mod_eq_of_lt (by omega)
      have h2 : k₂ % p = k₂ := Nat.mod_eq_of_lt (by omega)
      rwa [Nat.ModEq, h1, h2] at hkz
    · intro j hj
      rw [Finset.mem_Icc] at hj
      let k := ((a : ZMod p)⁻¹ * (j : ZMod p)).val
      have hjz : (j : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hj.1 (by omega)
      have hk_ne : k ≠ 0 := by
        intro hk
        have hz1 : (k : ZMod p) = 0 := by rw [hk]; simp
        have hz2 : ((a : ZMod p)⁻¹ * (j : ZMod p)) = 0 := by
          simpa [k, ZMod.natCast_zmod_val] using hz1
        exact mul_ne_zero (inv_ne_zero ha_nz) hjz hz2
      have hk0 : 0 < k := Nat.pos_of_ne_zero hk_ne
      have hkp : k < p := ZMod.val_lt _
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk0, by omega⟩, ?_⟩
      have hmod : ((a * k : ℕ) : ZMod p) = (j : ZMod p) := by
        push_cast
        rw [show (k : ZMod p) = (a : ZMod p)⁻¹ * (j : ZMod p) from ZMod.natCast_zmod_val _]
        rw [← mul_assoc, mul_inv_cancel₀ ha_nz, one_mul]
      rw [ZMod.natCast_eq_natCast_iff] at hmod
      exact Eq.trans hmod (Nat.mod_eq_of_lt (by omega))
    · intro k _; rfl
  have hprod_right := prod_add_mul_modEq_sq s r q (p : ℤ)
  have hprod_eq : ∏ k ∈ s, ((a : ℤ) * (k : ℤ)) = ∏ k ∈ s, (r k + (p : ℤ) * q k) :=
    Finset.prod_congr rfl fun k _ => hrq k
  rw [← hprod_eq, hprod_left, hbij] at hprod_right
  have hqp_p := qp_mul_p p a hp ha_ndvd
  have h_sub : (a : ℤ) ^ (p - 1) * (Nat.factorial (p - 1) : ℤ) =
      (Nat.factorial (p - 1) : ℤ) + (p : ℤ) * (qp p a * (Nat.factorial (p - 1) : ℤ)) := by
    have : (a : ℤ) ^ (p - 1) = 1 + (p : ℤ) * qp p a := by linarith
    rw [this]; ring
  rw [h_sub, Int.modEq_iff_dvd] at hprod_right
  have hdvd_p : (p : ℤ) ∣
      (∑ k ∈ s, q k * ∏ m ∈ s.erase k, r m) - qp p a * (Nat.factorial (p - 1) : ℤ) := by
    have h_ring : ((Nat.factorial (p - 1) : ℤ) + (p : ℤ) * ∑ k ∈ s, q k * ∏ m ∈ s.erase k, r m) -
        ((Nat.factorial (p - 1) : ℤ) + (p : ℤ) * (qp p a * (Nat.factorial (p - 1) : ℤ))) =
        (p : ℤ) * ((∑ k ∈ s, q k * ∏ m ∈ s.erase k, r m) -
          qp p a * (Nat.factorial (p - 1) : ℤ)) := by ring
    rw [h_ring, sq] at hprod_right
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hprod_right
  have hzmod : (qp p a : ZMod p) * (Nat.factorial (p - 1) : ZMod p) =
      ∑ k ∈ s, (q k : ZMod p) * ∏ m ∈ s.erase k, (r m : ZMod p) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at hdvd_p
    simpa only [Int.cast_mul, Int.cast_sum, Int.cast_prod, Int.cast_natCast] using hdvd_p
  have hr_zmod : ∀ m, (r m : ZMod p) = (a : ZMod p) * (m : ZMod p) := fun m => by
    dsimp [r]
    rw [← Int.natCast_mul, ← Int.natCast_mod, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul]
  have h_erase : ∀ k ∈ s,
      ∏ m ∈ s.erase k, (r m : ZMod p) =
        (Nat.factorial (p - 1) : ZMod p) * ((a : ZMod p) * (k : ZMod p))⁻¹ := by
    intro k hk
    have hmul := Finset.mul_prod_erase s (fun m => (r m : ZMod p)) hk
    rw [Finset.mem_Icc] at hk
    have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hk.1 (by omega)
    have hprod_r : ∏ m ∈ s, (r m : ZMod p) = (Nat.factorial (p - 1) : ZMod p) := by
      have := congr_arg (Int.cast (R := ZMod p)) hbij
      simpa using this
    rw [hprod_r, hr_zmod] at hmul
    apply mul_left_cancel₀ (mul_ne_zero ha_nz hkz)
    rw [hmul, mul_left_comm, mul_inv_cancel₀ (mul_ne_zero ha_nz hkz), mul_one]
  have hwilson : (Nat.factorial (p - 1) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hzmod2 : (qp p a : ZMod p) * (-1 : ZMod p) =
      ∑ k ∈ s, (q k : ZMod p) * ((-1 : ZMod p) * ((a : ZMod p) * (k : ZMod p))⁻¹) := by
    have h1 := hzmod
    rw [hwilson] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h_erase k hk, hwilson]
  have hqp_zmod : (qp p a : ZMod p) =
      ∑ k ∈ s, (q k : ZMod p) * ((a : ZMod p) * (k : ZMod p))⁻¹ := by
    have := congr_arg (· * (-1 : ZMod p)) hzmod2
    simp only [Finset.sum_mul] at this
    convert this using 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_; ring
  have ha_qp : (a : ZMod p) * (qp p a : ZMod p) =
      ∑ k ∈ s, ((a * k / p : ℕ) : ZMod p) * (k : ZMod p)⁻¹ := by
    rw [hqp_zmod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hk.1 (by omega)
    have hq_cast : (q k : ZMod p) = ((a * k / p : ℕ) : ZMod p) := by
      dsimp [q]
      rw [← Int.natCast_mul, ← Int.natCast_ediv, Int.cast_natCast]
    rw [hq_cast]
    field_simp [ha_nz, hkz]
  rw [ha_qp]
  have hdouble :
      ∑ k ∈ s, ((a * k / p : ℕ) : ZMod p) * (k : ZMod p)⁻¹ =
      ∑ j ∈ Finset.Icc 1 (a - 1), ∑ k ∈ Finset.Icc (j * p / a + 1) (p - 1), (k : ZMod p)⁻¹ := by
    have hq_sum : ∀ k ∈ s, ((a * k / p : ℕ) : ZMod p) =
        ∑ j ∈ Finset.Icc 1 (a - 1), (if j * p / a < k then (1 : ZMod p) else 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h_lt : a * k / p < a := by
        have : a * k < a * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        exact Nat.div_lt_of_lt_mul (by linarith)
      have h_le : a * k / p ≤ a - 1 := by omega
      have h_iff : ∀ j ∈ Finset.Icc 1 (a - 1), j * p / a < k ↔ j ≤ a * k / p := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj_lt : j * p ≠ a * k := by
          intro heq
          have hdvd : p ∣ a * k := ⟨j, by linarith⟩
          rcases hp.dvd_mul.mp hdvd with hpa | hpk
          · exact ha_ndvd hpa
          · exact Nat.not_dvd_of_pos_of_lt hk.1 (by omega) hpk
        constructor
        · intro hlt
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < a)] at hlt
          rw [Nat.le_div_iff_mul_le hp.pos]
          rw [mul_comm k a] at hlt
          omega
        · intro hle
          rw [Nat.le_div_iff_mul_le hp.pos] at hle
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < a), mul_comm k a]
          omega
      have hcard : ∑ j ∈ Finset.Icc 1 (a - 1), (if j * p / a < k then (1 : ℕ) else 0) = a * k / p := by
        have : ∑ j ∈ Finset.Icc 1 (a - 1), (if j ≤ a * k / p then 1 else 0) = a * k / p := by
          rw [← Finset.sum_filter]
          have hf : (Finset.Icc 1 (a - 1)).filter (fun j => j ≤ a * k / p) =
              Finset.Icc 1 (a * k / p) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hf, Finset.sum_const, Nat.card_Icc]
          simp
        rw [← this]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_congr (h_iff j hj) rfl rfl]
      have hcast := congr_arg (Nat.cast (R := ZMod p)) hcard
      simpa using hcast.symm
    calc
      ∑ k ∈ s, ((a * k / p : ℕ) : ZMod p) * (k : ZMod p)⁻¹
        = ∑ k ∈ s, (∑ j ∈ Finset.Icc 1 (a - 1),
            if j * p / a < k then (k : ZMod p)⁻¹ else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hq_sum k hk, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = ∑ j ∈ Finset.Icc 1 (a - 1), ∑ k ∈ s,
            (if j * p / a < k then (k : ZMod p)⁻¹ else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (a - 1), ∑ k ∈ Finset.Icc (j * p / a + 1) (p - 1),
            (k : ZMod p)⁻¹ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [s, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ =>
            ⟨⟨Nat.le_trans (Nat.le_add_left 1 (j * p / a)) h1, h2⟩, h1⟩⟩
  rw [hdouble, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hjp_lt : j * p / a < p :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (by omega) hp.pos)
  have hjp : j * p / a ≤ p - 1 := by omega
  rw [← Hmod_sub_eq_sum_Icc hjp, Hmod_p_sub_one_of_two_lt p hp2, zero_sub]

lemma lehmer_half (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    Hmod p (p / 2) = -2 * (qp p 2 : ZMod p) := by
  have hm := lehmer_master p 2 (by decide) (by omega)
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, one_mul] at hm
  norm_num at hm
  linear_combination hm

lemma lehmer_third (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    Hmod p (p / 3) = -(3 : ZMod p) / 2 * (qp p 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have := (prime_gt_three_props hp hp3).2.2.2
    omega
  have hm := lehmer_master p 3 (by decide) hp3
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at hm
  simp only [one_mul] at hm
  have hsymm : Hmod p (2 * p / 3) = Hmod p (p / 3) := by
    have heq : p - 1 - p / 3 = 2 * p / 3 := by omega
    rw [← heq]
    exact Hmod_symm p hp3 (p / 3) (by omega)
  rw [hsymm] at hm
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have hmul : (2 : ZMod p) * Hmod p (p / 3) = -(3 : ZMod p) * (qp p 3 : ZMod p) := by
    calc
      (2 : ZMod p) * Hmod p (p / 3) = -(-(Hmod p (p / 3) + Hmod p (p / 3))) := by ring
      _ = -((3 : ZMod p) * (qp p 3 : ZMod p)) := by rw [← hm]; norm_num
      _ = -(3 : ZMod p) * (qp p 3 : ZMod p) := by ring
  calc
    Hmod p (p / 3) = ((2 : ZMod p) * Hmod p (p / 3)) / 2 := by field_simp [h2]
    _ = -(3 : ZMod p) / 2 * (qp p 3 : ZMod p) := by rw [hmul]; ring

lemma lehmer_two_thirds (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    Hmod p (2 * p / 3) = -(3 : ZMod p) / 2 * (qp p 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have := (prime_gt_three_props hp hp3).2.2.2
    omega
  have heq : p - 1 - p / 3 = 2 * p / 3 := by omega
  rw [← heq, Hmod_symm p hp3 (p / 3) (by omega)]
  exact lehmer_third p hp3

private lemma lehmer_sixth_five [Fact (Nat.Prime 5)] :
    Hmod 5 (5 / 6) = -2 * (qp 5 2 : ZMod 5) - (3 : ZMod 5) / 2 * (qp 5 3 : ZMod 5) := by
  have h56 : 5 / 6 = 0 := by decide
  rw [h56]
  simp only [Hmod, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
  have hqp2 : qp 5 2 = 3 := by decide
  have hqp3 : qp 5 3 = 16 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := zmod_two_ne_zero (by decide)
  rw [hqp2, hqp3]
  apply mul_left_cancel₀ h2
  have h2_0 : (2 : ZMod 5) * 0 = 0 := mul_zero 2
  have h2_rhs : (2 : ZMod 5) * (-2 * (3 : ZMod 5) - (3 : ZMod 5) / 2 * (16 : ZMod 5)) = -60 := by
    field_simp [h2]
    ring
  have h60 : (-60 : ZMod 5) = 0 := by
    rw [show (-60 : ZMod 5) = -((5 * 12 : ℕ) : ZMod 5) by norm_num,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, neg_zero]
  rw [h2_0, show (-2 * ((3 : ℤ) : ZMod 5) - (3 : ZMod 5) / 2 * ((16 : ℤ) : ZMod 5)) =
    (-2 * (3 : ZMod 5) - (3 : ZMod 5) / 2 * (16 : ZMod 5)) by norm_num, h2_rhs, h60]

lemma lehmer_sixth (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    Hmod p (p / 6) = -2 * (qp p 2 : ZMod p) - (3 : ZMod p) / 2 * (qp p 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne p 5 with rfl | hp5
  · exact lehmer_sixth_five
  · have hp6 : 6 < p := by
      have h6 := (prime_gt_three_props hp hp3).2.2.2
      omega
    have hm := lehmer_master p 6 (by decide) hp6
    have hqp6 : (qp p 6 : ZMod p) = (qp p 2 : ZMod p) + (qp p 3 : ZMod p) := by
      have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      have h3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp3
      simpa using qp_mul p 2 3 h2 h3
    have hIcc : Finset.Icc 1 (6 - 1) = {1, 2, 3, 4, 5} := by decide
    rw [hIcc] at hm
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, OfNat.one_ne_ofNat, or_self, not_false_eq_true, one_mul] at hm
    have h26 : 2 * p / 6 = p / 3 := by omega
    have h36 : 3 * p / 6 = p / 2 := by omega
    have h46 : 4 * p / 6 = 2 * p / 3 := by omega
    have h56 : p - 1 - p / 6 = 5 * p / 6 := by
      have hmod6 := (prime_gt_three_props hp hp3).2.2.2
      omega
    rw [h26, h36, h46, ← h56, Hmod_symm p hp3 (p / 6) (by omega),
      lehmer_third p hp3, lehmer_half p hp3, lehmer_two_thirds p hp3, hqp6] at hm
    norm_num at hm
    have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
    have hmul : (2 : ZMod p) * Hmod p (p / 6) =
        -4 * (qp p 2 : ZMod p) - 3 * (qp p 3 : ZMod p) := by
      apply mul_left_cancel₀ h2
      field_simp [h2] at hm
      linear_combination hm
    calc
      Hmod p (p / 6) = ((2 : ZMod p) * Hmod p (p / 6)) / 2 := by field_simp [h2]
      _ = -2 * (qp p 2 : ZMod p) - (3 : ZMod p) / 2 * (qp p 3 : ZMod p) := by
        rw [hmul]
        field_simp [h2]
        ring

lemma lehmer_five_sixths (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    Hmod p (5 * p / 6) = -2 * (qp p 2 : ZMod p) - (3 : ZMod p) / 2 * (qp p 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hmod6 := (prime_gt_three_props hp hp3).2.2.2
  have h56 : p - 1 - p / 6 = 5 * p / 6 := by omega
  rw [← h56, Hmod_symm p hp3 (p / 6) (by omega)]
  exact lehmer_sixth p hp3

-- Part 5
private lemma Rmod_zero_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    Rmod p 0 = Hmod p (p / 6) / 6 := by
  have hp : p.Prime := Fact.out
  have hmod6 := (prime_gt_three_props hp hp3).2.2.2
  have h6 : (6 : ZMod p) ≠ 0 := zmod_six_ne_zero hp3
  have hfilt : (Finset.Icc 1 (p - 1)).filter (fun m => m % 6 = 0) =
      (Finset.Icc 1 (p / 6)).image (fun k => 6 * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hm0⟩
      refine ⟨m / 6, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [Rmod, hfilt, Finset.sum_image (by intro a _ b _ (h : 6 * a = 6 * b); omega),
    Hmod, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [mul_inv, div_eq_mul_inv, mul_comm]

private lemma Rmod_pos_eq {p r u shift : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (h1 : 6 * u - (6 - r) ≤ p - 1) (h2 : p - 1 < 6 * (u + 1) - (6 - r))
    (hcong : ((shift * 6 + (6 - r) : ℕ) : ZMod p) = 0) :
    Rmod p r = (Hmod p (shift + u) - Hmod p shift) / 6 := by
  have h6 : (6 : ZMod p) ≠ 0 := zmod_six_ne_zero hp3
  have hfilt : (Finset.Icc 1 (p - 1)).filter (fun m => m % 6 = r) =
      (Finset.Icc 1 u).image (fun k => 6 * k - (6 - r)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hmr⟩
      refine ⟨m / 6 + 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [Rmod, hfilt, Finset.sum_image]
  swap
  · intro a ha b hb (heq : 6 * a - (6 - r) = 6 * b - (6 - r))
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    omega
  rw [Hmod_sub_eq_sum_Icc (Nat.le_add_right shift u), Finset.sum_div]
  refine Finset.sum_bij (fun k _ => k + shift) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - shift, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : 6 - r ≤ 6 * k := by omega
    have hcast : ((6 * k - (6 - r) : ℕ) : ZMod p) = 6 * ((k + shift : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hk_le]
      push_cast
      have h0 : ((shift : ZMod p) * 6 + ((6 - r : ℕ) : ZMod p)) = 0 := by
        simpa using hcong
      linear_combination -h0
    rw [hcast, mul_inv, div_eq_mul_inv, mul_comm]

lemma Rmod_case1 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (h1 : p % 6 = 1) :
    Rmod p 0 = -(qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
    Rmod p 1 = (qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 ∧
    Rmod p 2 = -(qp p 2 : ZMod p) / 3 ∧
    Rmod p 3 = (qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
    Rmod p 4 = -(qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 ∧
    Rmod p 5 = (qp p 2 : ZMod p) / 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6 : ZMod p) ≠ 0 := zmod_six_ne_zero hp3
  set n := p / 6
  have hp_eq : p = 6 * n + 1 := by omega
  have h1n : n = p / 6 := rfl
  have h2n : 2 * n = p / 3 := by omega
  have h3n : 3 * n = p / 2 := by omega
  have h4n : 4 * n = 2 * p / 3 := by omega
  have h5n : 5 * n = 5 * p / 6 := by omega
  have h6n : 6 * n = p - 1 := by omega
  have hcong : ∀ s : ℕ, (((s * n) * 6 + s : ℕ) : ZMod p) = 0 := fun s => by
    have : (s * n) * 6 + s = s * p := by rw [hp_eq]; ring
    rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hr0 : Rmod p 0 = Hmod p (p / 6) / 6 := Rmod_zero_eq hp3
  have hr1 : Rmod p 1 = (Hmod p (p - 1) - Hmod p (5 * p / 6)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 1) (u := n) (shift := 5 * n)
      (by decide) (by decide) (by omega) (by omega) (hcong 5)
    rwa [show 5 * n + n = p - 1 by omega, h5n] at h
  have hr2 : Rmod p 2 = (Hmod p (5 * p / 6) - Hmod p (2 * p / 3)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 2) (u := n) (shift := 4 * n)
      (by decide) (by decide) (by omega) (by omega) (hcong 4)
    rwa [show 4 * n + n = 5 * p / 6 by omega, h4n] at h
  have hr3 : Rmod p 3 = (Hmod p (2 * p / 3) - Hmod p (p / 2)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 3) (u := n) (shift := 3 * n)
      (by decide) (by decide) (by omega) (by omega) (hcong 3)
    rwa [show 3 * n + n = 2 * p / 3 by omega, h3n] at h
  have hr4 : Rmod p 4 = (Hmod p (p / 2) - Hmod p (p / 3)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 4) (u := n) (shift := 2 * n)
      (by decide) (by decide) (by omega) (by omega) (hcong 2)
    rwa [show 2 * n + n = p / 2 by omega, h2n] at h
  have hr5 : Rmod p 5 = (Hmod p (p / 3) - Hmod p (p / 6)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 5) (u := n) (shift := 1 * n)
      (by decide) (by decide) (by omega) (by omega) (hcong 1)
    rwa [show 1 * n + n = p / 3 by omega, show 1 * n = p / 6 by omega] at h
  rw [hr0, hr1, hr2, hr3, hr4, hr5,
    Hmod_p_sub_one p hp3, lehmer_half p hp3, lehmer_third p hp3,
    lehmer_two_thirds p hp3, lehmer_sixth p hp3, lehmer_five_sixths p hp3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [h2, h3, h4, h6]; ring)

lemma Rmod_case5 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (h5 : p % 6 = 5) :
    Rmod p 0 = -(qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
    Rmod p 1 = (qp p 2 : ZMod p) / 3 ∧
    Rmod p 2 = -(qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 ∧
    Rmod p 3 = (qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
    Rmod p 4 = -(qp p 2 : ZMod p) / 3 ∧
    Rmod p 5 = (qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6 : ZMod p) ≠ 0 := zmod_six_ne_zero hp3
  set n := p / 6
  have hp_eq : p = 6 * n + 5 := by omega
  have h1n : n = p / 6 := rfl
  have h2n : 2 * n + 1 = p / 3 := by omega
  have h3n : 3 * n + 2 = p / 2 := by omega
  have h4n : 4 * n + 3 = 2 * p / 3 := by omega
  have h5n : 5 * n + 4 = 5 * p / 6 := by omega
  have h6n : 6 * n + 4 = p - 1 := by omega
  have hc1 : (((n * 6 + 5 : ℕ)) : ZMod p) = 0 := by
    have : n * 6 + 5 = p := by omega
    rw [this, ZMod.natCast_self]
  have hc2 : ((((2 * n + 1) * 6 + 4 : ℕ)) : ZMod p) = 0 := by
    have : (2 * n + 1) * 6 + 4 = 2 * p := by omega
    rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hc3 : ((((3 * n + 2) * 6 + 3 : ℕ)) : ZMod p) = 0 := by
    have : (3 * n + 2) * 6 + 3 = 3 * p := by omega
    rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hc4 : ((((4 * n + 3) * 6 + 2 : ℕ)) : ZMod p) = 0 := by
    have : (4 * n + 3) * 6 + 2 = 4 * p := by omega
    rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hc5 : ((((5 * n + 4) * 6 + 1 : ℕ)) : ZMod p) = 0 := by
    have : (5 * n + 4) * 6 + 1 = 5 * p := by omega
    rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hr0 : Rmod p 0 = Hmod p (p / 6) / 6 := Rmod_zero_eq hp3
  have hr1 : Rmod p 1 = (Hmod p (p / 3) - Hmod p (p / 6)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 1) (u := n + 1) (shift := n)
      (by decide) (by decide) (by omega) (by omega) hc1
    dsimp [n] at h
    rw [show p / 6 + (p / 6 + 1) = p / 3 by omega] at h
    exact h
  have hr2 : Rmod p 2 = (Hmod p (p / 2) - Hmod p (p / 3)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 2) (u := n + 1) (shift := 2 * n + 1)
      (by decide) (by decide) (by omega) (by omega) hc2
    rwa [show (2 * n + 1) + (n + 1) = p / 2 by omega, h2n] at h
  have hr3 : Rmod p 3 = (Hmod p (2 * p / 3) - Hmod p (p / 2)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 3) (u := n + 1) (shift := 3 * n + 2)
      (by decide) (by decide) (by omega) (by omega) hc3
    rwa [show (3 * n + 2) + (n + 1) = 2 * p / 3 by omega, h3n] at h
  have hr4 : Rmod p 4 = (Hmod p (5 * p / 6) - Hmod p (2 * p / 3)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 4) (u := n + 1) (shift := 4 * n + 3)
      (by decide) (by decide) (by omega) (by omega) hc4
    rwa [show (4 * n + 3) + (n + 1) = 5 * p / 6 by omega, h4n] at h
  have hr5 : Rmod p 5 = (Hmod p (p - 1) - Hmod p (5 * p / 6)) / 6 := by
    have h := Rmod_pos_eq hp3 (r := 5) (u := n) (shift := 5 * n + 4)
      (by decide) (by decide) (by omega) (by omega) hc5
    rwa [show (5 * n + 4) + n = p - 1 by omega, h5n] at h
  rw [hr0, hr1, hr2, hr3, hr4, hr5,
    Hmod_p_sub_one p hp3, lehmer_half p hp3, lehmer_third p hp3,
    lehmer_two_thirds p hp3, lehmer_sixth p hp3, lehmer_five_sixths p hp3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [h2, h3, h4, h6]; ring)

-- Part 6
private lemma chi3_three_add (a : ℤ) : chi3 (a + 1) + chi3 a + chi3 (a - 1) = 0 := by
  have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hm with h | h | h
  · have h1 : (a + 1) % 3 = 1 := by omega
    have h2 : (a - 1) % 3 = 2 := by omega
    simp [chi3, h, h1, h2]
  · have h1 : (a + 1) % 3 = 2 := by omega
    have h2 : (a - 1) % 3 = 0 := by omega
    simp [chi3, h, h1, h2]
  · have h1 : (a + 1) % 3 = 0 := by omega
    have h2 : (a - 1) % 3 = 1 := by omega
    simp [chi3, h, h1, h2]

private lemma chi3_eq_chi3_emod {a b : ℤ} (h : a % 3 = b % 3) : chi3 a = chi3 b := by
  simp [chi3, h]

private lemma sum_choose_two_k_add (n d : ℕ) :
    ∑ k ∈ Finset.range n, ((2 * k).choose (k + d) : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - d), ((2 * n).choose (n - d - j) : ℤ) * chi3 j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases lt_or_ge n d with hlt | hle
    · have hnd : n + 1 - d = 0 := by omega
      have h0 : ∑ k ∈ Finset.range (n + 1), ((2 * k).choose (k + d) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp [Nat.choose_eq_zero_of_lt (by omega : 2 * k < k + d)]
      rw [h0, hnd]
      simp
    · set m := n - d
      have hm1 : n + 1 - d = m + 1 := by omega
      rw [Finset.sum_range_succ, ih, hm1]
      have hsymm : (2 * n).choose (n + d) = (2 * n).choose m :=
        Nat.choose_symm_of_eq_add (by omega : 2 * n = (n + d) + m)
      have hpascal : ∀ r : ℕ, ((2 * n + 2).choose r : ℤ) =
          ((2 * n).choose r : ℤ) +
          2 * (if 1 ≤ r then ((2 * n).choose (r - 1) : ℤ) else 0) +
          (if 2 ≤ r then ((2 * n).choose (r - 2) : ℤ) else 0) := by
        intro r
        cases r with
        | zero => simp
        | succ r =>
          cases r with
          | zero => simp
          | succ r =>
            simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
            push_cast
            ring
      have h_rhs :
          ∑ j ∈ Finset.Icc 1 (m + 1), ((2 * (n + 1)).choose (m + 1 - j) : ℤ) * chi3 j =
          (∑ j ∈ Finset.Icc 1 (m + 1), ((2 * n).choose (m + 1 - j) : ℤ) * chi3 j) +
          2 * (∑ j ∈ Finset.Icc 1 (m + 1),
            (if 1 ≤ m + 1 - j then ((2 * n).choose (m + 1 - j - 1) : ℤ) else 0) * chi3 j) +
          (∑ j ∈ Finset.Icc 1 (m + 1),
            (if 2 ≤ m + 1 - j then ((2 * n).choose (m + 1 - j - 2) : ℤ) else 0) * chi3 j) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]
        simp_rw [hpascal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hs1 : ∑ j ∈ Finset.Icc 1 (m + 1), ((2 * n).choose (m + 1 - j) : ℤ) * chi3 j =
          ((2 * n).choose m : ℤ) +
          ∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 (j + 1) := by
        have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hc1 : chi3 ((1 : ℕ) : ℤ) = 1 := by simp [chi3]
        rw [Nat.add_sub_cancel, hc1, mul_one]
        congr 1
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          have hjeq : m + 1 - j = m - (j - 1) := by omega
          have hj1 : ((j : ℤ)) = ((j - 1 : ℕ) : ℤ) + 1 := by omega
          rw [hjeq, hj1]
      have hs2 : ∑ j ∈ Finset.Icc 1 (m + 1),
          (if 1 ≤ m + 1 - j then ((2 * n).choose (m + 1 - j - 1) : ℤ) else 0) * chi3 j =
          ∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 j := by
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.sub_self, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [if_pos (by omega), show m + 1 - j - 1 = m - j by omega]
      have hs3 : ∑ j ∈ Finset.Icc 1 (m + 1),
          (if 2 ≤ m + 1 - j then ((2 * n).choose (m + 1 - j - 2) : ℤ) else 0) * chi3 j =
          ∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 (j - 1) := by
        have h_eq : ∑ j ∈ Finset.Icc 1 (m + 1),
            (if 2 ≤ m + 1 - j then ((2 * n).choose (m + 1 - j - 2) : ℤ) else 0) * chi3 j =
            ∑ j ∈ Finset.Icc 1 (m - 1), ((2 * n).choose (m - 1 - j) : ℤ) * chi3 j := by
          rw [← Finset.sum_filter_ne_zero]
          have hsub : (Finset.Icc 1 (m + 1)).filter
              (fun j => (if 2 ≤ m + 1 - j then ((2 * n).choose (m + 1 - j - 2) : ℤ) else 0) *
                chi3 j ≠ 0) ⊆ Finset.Icc 1 (m - 1) := by
            intro j hj
            rw [Finset.mem_filter, Finset.mem_Icc] at hj
            rw [Finset.mem_Icc]
            by_contra hnot
            have : ¬ 2 ≤ m + 1 - j := by omega
            simp [this] at hj
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            rw [if_pos (by omega), show m + 1 - j - 2 = m - 1 - j by omega]
          · intro j hj hnot
            rw [Finset.mem_Icc] at hj
            rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
            by_contra hne
            exact hnot ⟨hj.1, by omega⟩ hne
        rw [h_eq]
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0]; simp
        · have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hc0 : chi3 ((1 : ℕ) - 1) = 0 := by simp [chi3]
          rw [hc0, mul_zero, zero_add]
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            refine ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Icc] at hj
            rw [show m - 1 - j = m - (j + 1) by omega]
            push_cast
            simp
      rw [h_rhs, hs1, hs2, hs3, hsymm]
      have hcomb :
          (∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 (j + 1)) +
          2 * (∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 j) +
          (∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 (j - 1)) =
          ∑ j ∈ Finset.Icc 1 m, ((2 * n).choose (m - j) : ℤ) * chi3 j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h3 := chi3_three_add (j : ℤ)
        linear_combination ((2 * n).choose (m - j) : ℤ) * h3
      linarith

private lemma catalan_eq_choose_sub (k : ℕ) :
    (catalan k : ℤ) = ((2 * k).choose k : ℤ) - ((2 * k).choose (k + 1) : ℤ) := by
  have h1 : ((k + 1 : ℤ) * (catalan k : ℤ)) = ((2 * k).choose k : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have h2 : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
    simpa [show 2 * k - k = k by omega] using Nat.choose_succ_right_eq (2 * k) k
  have h2z : ((k + 1 : ℤ) * ((2 * k).choose (k + 1) : ℤ)) = (k : ℤ) * ((2 * k).choose k : ℤ) := by
    have := congr_arg (Nat.cast (R := ℤ)) h2
    push_cast at this
    linarith
  apply mul_left_cancel₀ (by positivity : (k + 1 : ℤ) ≠ 0)
  linarith

private lemma sum_catalan_exact (n : ℕ) :
    ∑ k ∈ Finset.range n, (catalan k : ℤ) =
      ∑ m ∈ Finset.range n,
        ((2 * n).choose m : ℤ) * (chi3 ((n : ℤ) - m) - chi3 ((n : ℤ) - 1 - m)) := by
  simp_rw [catalan_eq_choose_sub, Finset.sum_sub_distrib]
  have h0 := sum_choose_two_k_add n 0
  have h1 := sum_choose_two_k_add n 1
  simp only [add_zero, Nat.sub_zero] at h0
  rw [h0, h1]
  have hs0 : ∑ j ∈ Finset.Icc 1 n, ((2 * n).choose (n - j) : ℤ) * chi3 j =
      ∑ m ∈ Finset.range n, ((2 * n).choose m : ℤ) * chi3 ((n : ℤ) - m) := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      refine ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      congr 2; omega
  have hs1 : ∑ j ∈ Finset.Icc 1 (n - 1), ((2 * n).choose (n - 1 - j) : ℤ) * chi3 j =
      ∑ m ∈ Finset.range n, ((2 * n).choose m : ℤ) * chi3 ((n : ℤ) - 1 - m) := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have hr : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hr, Finset.sum_insert (by simp)]
      have hc0 : chi3 ((n : ℤ) - 1 - (n - 1 : ℕ)) = 0 := by
        have : (n : ℤ) - 1 - ((n - 1 : ℕ) : ℤ) = 0 := by omega
        rw [this]; simp [chi3]
      rw [hc0, mul_zero, zero_add]
      refine Finset.sum_bij (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        refine ⟨n - 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        congr 2; omega
  rw [hs0, hs1]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma p_dvd_choose_self_div_zmod {p k : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    p ∣ p.choose k ∧
      (((p.choose k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) / (k : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) (by omega)
  refine ⟨hdvd, ?_⟩
  have hmul := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
  have hp1 : p - 1 + 1 = p := by omega
  have hk1' : k - 1 + 1 = k := by omega
  rw [hp1, hk1'] at hmul
  have hdiv : p.choose k / p * k = (p - 1).choose (k - 1) := by
    apply mul_left_cancel₀ hp.ne_zero
    calc
      p * (p.choose k / p * k) = (p * (p.choose k / p)) * k := by ring
      _ = p.choose k * k := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (p - 1).choose (k - 1) := hmul.symm
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (p - 1) (k - 1)
  have hzdesc : ((p - 1).descFactorial (k - 1) : ZMod p) =
      (-1 : ZMod p) ^ (k - 1) * (Nat.factorial (k - 1) : ZMod p) :=
    ZMod.cast_descFactorial (by omega)
  have hfac_nz : (Nat.factorial (k - 1) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.dvd_factorial.not.mpr (by omega)
  have hchoose_zmod : ((p - 1).choose (k - 1) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    apply mul_right_cancel₀ hfac_nz
    have h1 : (Nat.factorial (k - 1) : ZMod p) * ((p - 1).choose (k - 1) : ZMod p) =
        ((p - 1).descFactorial (k - 1) : ZMod p) := by
      rw [← Nat.cast_mul, hdesc]
    rw [mul_comm, h1, hzdesc, mul_comm]
  have hdiv_zmod : ((p.choose k / p : ℕ) : ZMod p) * (k : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    have := congr_arg (Nat.cast (R := ZMod p)) hdiv
    rw [Nat.cast_mul] at this
    rwa [hchoose_zmod] at this
  have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hk1 (by omega)
  field_simp [hkz]
  exact hdiv_zmod

private lemma p_dvd_choose_two_p_div_zmod {p m : ℕ} [Fact p.Prime] (hm1 : 1 ≤ m) (hmp : m ≤ p - 1) :
    p ∣ (2 * p).choose m ∧
      ((((2 * p).choose m / p : ℕ) : ZMod p) = 2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hmul := Nat.add_one_mul_choose_eq (2 * p - 1) (m - 1)
  have h2p : 2 * p - 1 + 1 = 2 * p := by omega
  have hm1' : m - 1 + 1 = m := by omega
  rw [h2p, hm1'] at hmul
  have hdvd_mul : p ∣ (2 * p).choose m * m := ⟨2 * (2 * p - 1).choose (m - 1), by linarith⟩
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm1 (by omega))
  have hdvd : p ∣ (2 * p).choose m := hcop.dvd_of_dvd_mul_right hdvd_mul
  refine ⟨hdvd, ?_⟩
  have hdiv : ((2 * p).choose m / p) * m = 2 * (2 * p - 1).choose (m - 1) := by
    apply mul_left_cancel₀ hp.ne_zero
    calc
      p * (((2 * p).choose m / p) * m) = (p * ((2 * p).choose m / p)) * m := by ring
      _ = (2 * p).choose m * m := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (2 * (2 * p - 1).choose (m - 1)) := by linarith
  have hlucas : ((2 * p - 1).choose (m - 1) : ZMod p) = ((p - 1).choose (m - 1) : ZMod p) := by
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := 2 * p - 1) (k := m - 1) (p := p)
    have h1 : (2 * p - 1) % p = p - 1 := by
      have : 2 * p - 1 = (p - 1) + p * 1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 * p - 1) / p = 1 := by
      have : 2 * p - 1 = (p - 1) + p * 1 := by omega
      rw [this, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    have h3 : (m - 1) % p = m - 1 := Nat.mod_eq_of_lt (by omega)
    have h4 : (m - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, h3, h4] at hL
    simp only [Nat.choose_zero_right] at hL
    rw [← ZMod.intCast_eq_intCast_iff] at hL
    simpa using hL
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (p - 1) (m - 1)
  have hzdesc : ((p - 1).descFactorial (m - 1) : ZMod p) =
      (-1 : ZMod p) ^ (m - 1) * (Nat.factorial (m - 1) : ZMod p) :=
    ZMod.cast_descFactorial (by omega)
  have hfac_nz : (Nat.factorial (m - 1) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.dvd_factorial.not.mpr (by omega)
  have hchoose_zmod : ((p - 1).choose (m - 1) : ZMod p) = (-1 : ZMod p) ^ (m - 1) := by
    apply mul_right_cancel₀ hfac_nz
    have h1 : (Nat.factorial (m - 1) : ZMod p) * ((p - 1).choose (m - 1) : ZMod p) =
        ((p - 1).descFactorial (m - 1) : ZMod p) := by
      rw [← Nat.cast_mul, hdesc]
    rw [mul_comm, h1, hzdesc, mul_comm]
  have hdiv_zmod : (((2 * p).choose m / p : ℕ) : ZMod p) * (m : ZMod p) =
      2 * (-1 : ZMod p) ^ (m - 1) := by
    have := congr_arg (Nat.cast (R := ZMod p)) hdiv
    rw [Nat.cast_mul, Nat.cast_mul] at this
    norm_num at this
    rwa [hlucas, hchoose_zmod] at this
  have hmz : (m : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hm1 (by omega)
  field_simp [hmz]
  exact hdiv_zmod

private lemma sum_weighted_inv_eq_Rmod {p : ℕ} (w : ℕ → ZMod p) :
    ∑ m ∈ Finset.Icc 1 (p - 1), w (m % 6) * (m : ZMod p)⁻¹ =
      w 0 * Rmod p 0 + w 1 * Rmod p 1 + w 2 * Rmod p 2 +
      w 3 * Rmod p 3 + w 4 * Rmod p 4 + w 5 * Rmod p 5 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (p - 1)) (t := Finset.range 6)
    (g := fun m => m % 6) (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m (by decide)))
    (fun m => w (m % 6) * (m : ZMod p)⁻¹)
  rw [← hfib]
  have hcongr : ∑ r ∈ Finset.range 6,
      ∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 6 = r), w (m % 6) * (m : ZMod p)⁻¹ =
      ∑ r ∈ Finset.range 6, w r * Rmod p r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Rmod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    rw [hm.2]
  rw [hcongr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private lemma neg_one_pow_sub_one_eq {p m : ℕ} (hm : 1 ≤ m) :
    (-1 : ZMod p) ^ (m - 1) = if (m % 6) % 2 = 1 then (1 : ZMod p) else -1 := by
  have hmod2 : m % 2 = (m % 6) % 2 := (Nat.mod_mod_of_dvd m (by decide : 2 ∣ 6)).symm
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · have h1 : m - 1 = 2 * ((m - 1) / 2) + 1 := by omega
    rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hif : (m % 6) % 2 ≠ 1 := by omega
    rw [if_neg hif]
  · have h1 : m - 1 = 2 * ((m - 1) / 2) := by omega
    rw [h1, pow_mul, neg_one_sq, one_pow]
    have hif : (m % 6) % 2 = 1 := by omega
    rw [if_pos hif]

private lemma sum_chi3_sub_weighted_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ m ∈ Finset.Icc 1 (p - 1),
      ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - m) : ZMod p) = 0 ∧
    ∑ m ∈ Finset.Icc 1 (p - 1),
      ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - 1 - m) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hp6 := (prime_gt_three_props hp hp3).2.2.2
  rcases hp6 with h1 | h5
  · obtain ⟨r0, r1, r2, r3, r4, r5⟩ := Rmod_case1 p hp3 h1
    let w1 : ℕ → ZMod p := fun r => match r with
      | 0 => -1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | _ => -1
    let w2 : ℕ → ZMod p := fun r => match r with
      | 0 => 0 | 1 => -1 | 2 => -1 | 3 => 0 | 4 => 1 | _ => 1
    have hc1 : ∀ m : ℕ, 1 ≤ m →
        ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - m) : ZMod p) =
        w1 (m % 6) * (m : ZMod p)⁻¹ := fun m hm => by
      have hsub : chi3 ((p : ℤ) - m) = chi3 (1 - ((m % 6 : ℕ) : ℤ)) :=
        chi3_eq_chi3_emod (by omega)
      rw [neg_one_pow_sub_one_eq hm, div_eq_mul_inv, hsub]
      have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm6 with hr | hr | hr | hr | hr | hr <;> (rw [hr]; norm_num [chi3, w1])
    have hc2 : ∀ m : ℕ, 1 ≤ m →
        ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - 1 - m) : ZMod p) =
        w2 (m % 6) * (m : ZMod p)⁻¹ := fun m hm => by
      have hsub : chi3 ((p : ℤ) - 1 - m) = chi3 (-((m % 6 : ℕ) : ℤ)) :=
        chi3_eq_chi3_emod (by omega)
      rw [neg_one_pow_sub_one_eq hm, div_eq_mul_inv, hsub]
      have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm6 with hr | hr | hr | hr | hr | hr <;> (rw [hr]; norm_num [chi3, w2])
    constructor
    · rw [Finset.sum_congr rfl (fun m hm => hc1 m (Finset.mem_Icc.mp hm).1)]
      rw [sum_weighted_inv_eq_Rmod w1]
      dsimp [w1]
      rw [r0, r2, r3, r5]
      field_simp [h2, h3, h4]
      ring
    · rw [Finset.sum_congr rfl (fun m hm => hc2 m (Finset.mem_Icc.mp hm).1)]
      rw [sum_weighted_inv_eq_Rmod w2]
      dsimp [w2]
      rw [r1, r2, r4, r5]
      field_simp [h2, h3, h4]
      ring
  · obtain ⟨r0, r1, r2, r3, r4, r5⟩ := Rmod_case5 p hp3 h5
    let w1 : ℕ → ZMod p := fun r => match r with
      | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | _ => 0
    let w2 : ℕ → ZMod p := fun r => match r with
      | 0 => -1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | _ => -1
    have hc1 : ∀ m : ℕ, 1 ≤ m →
        ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - m) : ZMod p) =
        w1 (m % 6) * (m : ZMod p)⁻¹ := fun m hm => by
      have hsub : chi3 ((p : ℤ) - m) = chi3 (2 - ((m % 6 : ℕ) : ℤ)) :=
        chi3_eq_chi3_emod (by omega)
      rw [neg_one_pow_sub_one_eq hm, div_eq_mul_inv, hsub]
      have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm6 with hr | hr | hr | hr | hr | hr <;> (rw [hr]; norm_num [chi3, w1])
    have hc2 : ∀ m : ℕ, 1 ≤ m →
        ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - 1 - m) : ZMod p) =
        w2 (m % 6) * (m : ZMod p)⁻¹ := fun m hm => by
      have hsub : chi3 ((p : ℤ) - 1 - m) = chi3 (1 - ((m % 6 : ℕ) : ℤ)) :=
        chi3_eq_chi3_emod (by omega)
      rw [neg_one_pow_sub_one_eq hm, div_eq_mul_inv, hsub]
      have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm6 with hr | hr | hr | hr | hr | hr <;> (rw [hr]; norm_num [chi3, w2])
    constructor
    · rw [Finset.sum_congr rfl (fun m hm => hc1 m (Finset.mem_Icc.mp hm).1)]
      rw [sum_weighted_inv_eq_Rmod w1]
      dsimp [w1]
      rw [r0, r1, r3, r4]
      field_simp [h2, h3, h4]
      ring
    · rw [Finset.sum_congr rfl (fun m hm => hc2 m (Finset.mem_Icc.mp hm).1)]
      rw [sum_weighted_inv_eq_Rmod w2]
      dsimp [w2]
      rw [r0, r2, r3, r5]
      field_simp [h2, h3, h4]
      ring

lemma sum_centralBinom_mod_sq (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∑ k ∈ Finset.range p, ((2 * k).choose k : ℤ) ≡ jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [jacobiSym_three_eq_chi3 p hp hp3]
  have hid := sum_choose_two_k_add p 0
  simp only [add_zero, Nat.sub_zero] at hid
  rw [hid]
  have hreindex : ∑ j ∈ Finset.Icc 1 p, ((2 * p).choose (p - j) : ℤ) * chi3 j =
      ∑ m ∈ Finset.range p, ((2 * p).choose m : ℤ) * chi3 ((p : ℤ) - m) := by
    refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      refine ⟨p - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 2; omega
  rw [hreindex]
  have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero]
  have hdvd_sum : (p : ℤ) ^ 2 ∣
      ∑ m ∈ Finset.Icc 1 (p - 1), ((2 * p).choose m : ℤ) * chi3 ((p : ℤ) - m) := by
    have hfactor : ∑ m ∈ Finset.Icc 1 (p - 1), ((2 * p).choose m : ℤ) * chi3 ((p : ℤ) - m) =
        (p : ℤ) * ∑ m ∈ Finset.Icc 1 (p - 1),
          (((2 * p).choose m / p : ℕ) : ℤ) * chi3 ((p : ℤ) - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hd := (p_dvd_choose_two_p_div_zmod hm.1 hm.2).1
      have hmul : (2 * p).choose m = p * ((2 * p).choose m / p) := (Nat.mul_div_cancel' hd).symm
      nth_rw 1 [hmul]
      rw [Nat.cast_mul]
      ring
    rw [hfactor, sq]
    apply mul_dvd_mul_left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hz := (sum_chi3_sub_weighted_zero p hp3).1
    calc
      ∑ m ∈ Finset.Icc 1 (p - 1),
          (((2 * p).choose m / p : ℕ) : ZMod p) * (chi3 ((p : ℤ) - m) : ZMod p)
        = ∑ m ∈ Finset.Icc 1 (p - 1),
            (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - m) : ZMod p) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [(p_dvd_choose_two_p_div_zmod hm.1 hm.2).2]
      _ = 2 * ∑ m ∈ Finset.Icc 1 (p - 1),
            ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - m) : ZMod p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by rw [hz, mul_zero]
  rw [Int.modEq_iff_dvd]
  simpa using hdvd_sum

lemma sum_catalan_mod_sq (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    2 * ∑ k ∈ Finset.range p, (catalan k : ℤ) ≡ 3 * jacobiSym (p : ℤ) 3 - 1 [ZMOD (p : ℤ) ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [jacobiSym_three_eq_chi3 p hp hp3, sum_catalan_exact p]
  have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero, mul_add]
  have hconst : 2 * (chi3 (p : ℤ) - chi3 ((p : ℤ) - 1)) = 3 * chi3 (p : ℤ) - 1 := by
    have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have := (prime_gt_three_props hp hp3).2.2.2; omega
    rcases hm3 with h | h
    · have h1 : (p : ℤ) % 3 = 1 := by omega
      have h2 : ((p : ℤ) - 1) % 3 = 0 := by omega
      simp [chi3, h1, h2]
    · have h1 : (p : ℤ) % 3 = 2 := by omega
      have h2 : ((p : ℤ) - 1) % 3 = 1 := by omega
      simp [chi3, h1, h2]
  rw [hconst]
  have hdvd_sum : (p : ℤ) ^ 2 ∣
      2 * ∑ m ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose m : ℤ) * (chi3 ((p : ℤ) - m) - chi3 ((p : ℤ) - 1 - m)) := by
    apply dvd_mul_of_dvd_right
    have hfactor : ∑ m ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose m : ℤ) * (chi3 ((p : ℤ) - m) - chi3 ((p : ℤ) - 1 - m)) =
        (p : ℤ) * ∑ m ∈ Finset.Icc 1 (p - 1),
          (((2 * p).choose m / p : ℕ) : ℤ) * (chi3 ((p : ℤ) - m) - chi3 ((p : ℤ) - 1 - m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hd := (p_dvd_choose_two_p_div_zmod hm.1 hm.2).1
      have hmul : (2 * p).choose m = p * ((2 * p).choose m / p) := (Nat.mul_div_cancel' hd).symm
      nth_rw 1 [hmul]
      rw [Nat.cast_mul]
      ring
    rw [hfactor, sq]
    apply mul_dvd_mul_left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    have hz := sum_chi3_sub_weighted_zero p hp3
    calc
      ∑ m ∈ Finset.Icc 1 (p - 1),
          (((2 * p).choose m / p : ℕ) : ZMod p) *
            ((chi3 ((p : ℤ) - m) : ZMod p) - (chi3 ((p : ℤ) - 1 - m) : ZMod p))
        = ∑ m ∈ Finset.Icc 1 (p - 1),
            (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) *
              ((chi3 ((p : ℤ) - m) : ZMod p) - (chi3 ((p : ℤ) - 1 - m) : ZMod p)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [(p_dvd_choose_two_p_div_zmod hm.1 hm.2).2]
      _ = 2 * ((∑ m ∈ Finset.Icc 1 (p - 1),
            ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - m) : ZMod p)) -
          (∑ m ∈ Finset.Icc 1 (p - 1),
            ((-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (chi3 ((p : ℤ) - 1 - m) : ZMod p))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by rw [hz.1, hz.2, sub_self, mul_zero]
  rw [Int.modEq_iff_dvd]
  simpa using hdvd_sum

-- Part 7
private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma zsqrtd_omega_pow_re (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ((⟨1, 1⟩ : Zsqrtd (-3)) ^ p).re = (2 : ℤ) ^ (p - 1) := by
  have hp6 := (prime_gt_three_props hp hp3).2.2.2
  have h3 : (⟨1, 1⟩ : Zsqrtd (-3)) ^ 3 = ⟨-8, 0⟩ := by
    ext <;> simp [pow_succ]
  have h2 : (⟨1, 1⟩ : Zsqrtd (-3)) ^ 2 = ⟨-2, 2⟩ := by
    ext <;> simp [pow_two]
  have h8 : ∀ m : ℕ, (⟨-8, 0⟩ : Zsqrtd (-3)) ^ m = ⟨(-8 : ℤ) ^ m, 0⟩ := fun m => by
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext <;> simp [pow_succ]
  rcases hp6 with h1 | h5
  · set n := p / 6
    have hp_eq : p = 3 * (2 * n) + 1 := by omega
    rw [hp_eq, pow_add, pow_mul, h3, h8, pow_one]
    simp only [Zsqrtd.re_mul, mul_zero, add_zero, mul_one]
    have hp_sub : 3 * (2 * n) + 1 - 1 = 6 * n := by omega
    rw [hp_sub]
    calc
      (-8 : ℤ) ^ (2 * n) = ((-8 : ℤ) ^ 2) ^ n := by rw [pow_mul]
      _ = ((2 : ℤ) ^ 6) ^ n := by norm_num
      _ = (2 : ℤ) ^ (6 * n) := by rw [← pow_mul]
  · set n := p / 6
    have hp_eq : p = 3 * (2 * n + 1) + 2 := by omega
    rw [hp_eq, pow_add, pow_mul, h3, h8, h2]
    simp only [Zsqrtd.re_mul, mul_zero, zero_mul, add_zero]
    have hp_sub : 3 * (2 * n + 1) + 2 - 1 = 6 * n + 4 := by omega
    rw [hp_sub]
    calc
      (-8 : ℤ) ^ (2 * n + 1) * (-2 : ℤ)
        = ((-(2 : ℤ) ^ 3) ^ (2 * n + 1)) * (-2 : ℤ) := by norm_num
      _ = ((2 : ℤ) ^ 3) ^ (2 * n + 1) * 2 := by rw [Odd.neg_pow (by simp)]; ring
      _ = (2 : ℤ) ^ (3 * (2 * n + 1)) * 2 := by rw [← pow_mul]
      _ = (2 : ℤ) ^ (6 * n + 4) := by rw [show 6 * n + 4 = 3 * (2 * n + 1) + 1 by omega, pow_succ]

private lemma zsqrtd_sqrtd_pow_re (c : ℤ) :
    ∀ k : ℕ,
      (Zsqrtd.sqrtd ^ (2 * k) * (c : Zsqrtd (-3)) : Zsqrtd (-3)).re = (-3 : ℤ) ^ k * c ∧
      (Zsqrtd.sqrtd ^ (2 * k + 1) * (c : Zsqrtd (-3)) : Zsqrtd (-3)).re = 0 := by
  have hsq : (Zsqrtd.sqrtd : Zsqrtd (-3)) ^ 2 = ⟨-3, 0⟩ := by
    ext <;> simp [pow_two]
  have hpow : ∀ k : ℕ, (Zsqrtd.sqrtd : Zsqrtd (-3)) ^ (2 * k) = ⟨(-3 : ℤ) ^ k, 0⟩ := fun k => by
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, hsq]
      ext <;> simp [pow_succ]
  intro k
  constructor
  · rw [hpow k]
    simp
  · rw [pow_succ, hpow k]
    simp

lemma sum_neg3_pow_div_k_mod_p (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p / 2), ((-3 : ZMod p) ^ k / (k : ZMod p)) = -2 * (qp p 2 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have h_omega : (⟨1, 1⟩ : Zsqrtd (-3)) = 1 + Zsqrtd.sqrtd := by ext <;> simp
  have hbin : ((⟨1, 1⟩ : Zsqrtd (-3)) ^ p).re =
      ∑ k ∈ Finset.range (p / 2 + 1), (p.choose (2 * k) : ℤ) * (-3 : ℤ) ^ k := by
    rw [h_omega, add_comm, add_pow]
    have hsum_re : ∀ (s : Finset ℕ) (f : ℕ → Zsqrtd (-3)),
        (∑ m ∈ s, f m).re = ∑ m ∈ s, (f m).re := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]
    rw [hsum_re]
    have hp1 : p + 1 = 2 * (p / 2 + 1) := by omega
    rw [hp1, sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [one_pow, mul_one]
    have hre := zsqrtd_sqrtd_pow_re (p.choose (2 * k) : ℤ) k
    have hre' := zsqrtd_sqrtd_pow_re (p.choose (2 * k + 1) : ℤ) k
    have hc1 : ((p.choose (2 * k) : ℕ) : Zsqrtd (-3)) =
        ((p.choose (2 * k) : ℤ) : Zsqrtd (-3)) := by norm_cast
    have hc2 : ((p.choose (2 * k + 1) : ℕ) : Zsqrtd (-3)) =
        ((p.choose (2 * k + 1) : ℤ) : Zsqrtd (-3)) := by norm_cast
    rw [hc1, hc2, hre.1, hre'.2, add_zero, mul_comm]
  have hid : (2 : ℤ) ^ (p - 1) - 1 =
      ∑ k ∈ Finset.Icc 1 (p / 2), (p.choose (2 * k) : ℤ) * (-3 : ℤ) ^ k := by
    rw [← zsqrtd_omega_pow_re p hp hp3, hbin]
    have hr : Finset.range (p / 2 + 1) = insert 0 (Finset.Icc 1 (p / 2)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    ring
  have hdiv : (p : ℤ) * qp p 2 =
      (p : ℤ) * ∑ k ∈ Finset.Icc 1 (p / 2), ((p.choose (2 * k) / p : ℕ) : ℤ) * (-3 : ℤ) ^ k := by
    have hqp2_p := qp_mul_p p 2 hp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    norm_num at hqp2_p
    rw [hqp2_p, hid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hd := (p_dvd_choose_self_div_zmod (p := p) (k := 2 * k) (by omega) (by omega)).1
    have hmul : p.choose (2 * k) = p * (p.choose (2 * k) / p) := (Nat.mul_div_cancel' hd).symm
    nth_rw 1 [hmul]
    rw [Nat.cast_mul]
    ring
  have hqp2 : qp p 2 =
      ∑ k ∈ Finset.Icc 1 (p / 2), ((p.choose (2 * k) / p : ℕ) : ℤ) * (-3 : ℤ) ^ k :=
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) hdiv
  have hzmod : (qp p 2 : ZMod p) =
      ∑ k ∈ Finset.Icc 1 (p / 2), ((p.choose (2 * k) / p : ℕ) : ZMod p) * (-3 : ZMod p) ^ k := by
    have := congr_arg (Int.cast (R := ZMod p)) hqp2
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast] using this
  have hsum_zmod : (qp p 2 : ZMod p) =
      -(2 : ZMod p)⁻¹ * ∑ k ∈ Finset.Icc 1 (p / 2), ((-3 : ZMod p) ^ k / (k : ZMod p)) := by
    rw [hzmod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hdiv_zmod := (p_dvd_choose_self_div_zmod (p := p) (k := 2 * k) (by omega) (by omega)).2
    have hodd_pow : (-1 : ZMod p) ^ (2 * k - 1) = -1 := by
      have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hdiv_zmod, hodd_pow]
    push_cast
    have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hk.1 (by omega)
    field_simp [h2, hkz]
  calc
    ∑ k ∈ Finset.Icc 1 (p / 2), ((-3 : ZMod p) ^ k / (k : ZMod p))
      = (-2 : ZMod p) * (-(2 : ZMod p)⁻¹ *
          ∑ k ∈ Finset.Icc 1 (p / 2), ((-3 : ZMod p) ^ k / (k : ZMod p))) := by
        field_simp [h2]
    _ = -2 * (qp p 2 : ZMod p) := by rw [← hsum_zmod]

private lemma granville_neg3 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((-3 : ZMod p) ^ k / (k : ZMod p)) =
      3 * (qp p 3 : ZMod p) - 8 * (qp p 2 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd_nat : Odd p := hp.odd_of_ne_two (prime_gt_three_props hp hp3).1
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  have hadd : (-3 + (-1 : ℤ)) ^ p =
      (-1 : ℤ) + (-3 : ℤ) ^ p +
      ∑ k ∈ Finset.Icc 1 (p - 1), (-3 : ℤ) ^ k * (-1 : ℤ) ^ (p - k) * (p.choose k : ℤ) := by
    rw [add_pow, Finset.sum_range_succ]
    have hp0 : p.choose p = 1 := Nat.choose_self p
    rw [Nat.sub_self, pow_zero, mul_one, hp0, Nat.cast_one, mul_one]
    have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hpow_neg : (-1 : ℤ) ^ p = -1 := hodd_nat.neg_one_pow
    rw [hpow_neg]
    ring
  have hid : (-4 : ℤ) ^ p - (-3 : ℤ) ^ p + 1 =
      ∑ k ∈ Finset.Icc 1 (p - 1), (-3 : ℤ) ^ k * (-1 : ℤ) ^ (p - k) * (p.choose k : ℤ) := by
    have : (-3 + (-1 : ℤ)) ^ p = (-4 : ℤ) ^ p := by norm_num
    linarith
  have h4p : (-4 : ℤ) ^ p = -(4 : ℤ) ^ p := by
    rw [show (-4 : ℤ) = -(4 : ℤ) by norm_num, hodd_nat.neg_pow]
  have h3p : (-3 : ℤ) ^ p = -(3 : ℤ) ^ p := by
    rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, hodd_nat.neg_pow]
  have hlhs : (-4 : ℤ) ^ p - (-3 : ℤ) ^ p + 1 = (p : ℤ) * (3 * qp p 3 - 4 * qp p 4) := by
    have hq3 := qp_mul_p p 3 hp (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
    have hq4 := qp_mul_p p 4 hp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    norm_num at hq3 hq4
    rw [h4p, h3p]
    have h4pow : (4 : ℤ) ^ p = 4 * (4 : ℤ) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    have h3pow : (3 : ℤ) ^ p = 3 * (3 : ℤ) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    rw [h4pow, h3pow]
    linarith
  have hrhs : ∑ k ∈ Finset.Icc 1 (p - 1), (-3 : ℤ) ^ k * (-1 : ℤ) ^ (p - k) * (p.choose k : ℤ) =
      (p : ℤ) * ∑ k ∈ Finset.Icc 1 (p - 1),
        (-3 : ℤ) ^ k * (-1 : ℤ) ^ (p - k) * ((p.choose k / p : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hd := (p_dvd_choose_self_div_zmod (p := p) (k := k) hk.1 hk.2).1
    have hmul : p.choose k = p * (p.choose k / p) := (Nat.mul_div_cancel' hd).symm
    nth_rw 1 [hmul]
    rw [Nat.cast_mul]
    ring
  have hcancel : 3 * qp p 3 - 4 * qp p 4 =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        (-3 : ℤ) ^ k * (-1 : ℤ) ^ (p - k) * ((p.choose k / p : ℕ) : ℤ) :=
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (hlhs.symm.trans (hid.trans hrhs))
  have hzmod : 3 * (qp p 3 : ZMod p) - 4 * (qp p 4 : ZMod p) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        (-3 : ZMod p) ^ k * (-1 : ZMod p) ^ (p - k) * ((p.choose k / p : ℕ) : ZMod p) := by
    have := congr_arg (Int.cast (R := ZMod p)) hcancel
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_natCast] using this
  have hqp4 : (qp p 4 : ZMod p) = 2 * (qp p 2 : ZMod p) := by
    have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h := qp_mul p 2 2 h2 h2
    norm_num at h
    rw [h]; ring
  rw [hqp4] at hzmod
  calc
    ∑ k ∈ Finset.Icc 1 (p - 1), ((-3 : ZMod p) ^ k / (k : ZMod p))
      = ∑ k ∈ Finset.Icc 1 (p - 1),
          (-3 : ZMod p) ^ k * (-1 : ZMod p) ^ (p - k) * ((p.choose k / p : ℕ) : ZMod p) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [(p_dvd_choose_self_div_zmod (p := p) (k := k) hk.1 hk.2).2]
        have hpar : (-1 : ZMod p) ^ (p - k) = (-1 : ZMod p) ^ (k - 1) := by
          have : (p - k) % 2 = (k - 1) % 2 := by omega
          rcases Nat.mod_two_eq_zero_or_one (k - 1) with hk0 | hk1
          · rw [show p - k = 2 * ((p - k) / 2) by omega, show k - 1 = 2 * ((k - 1) / 2) by omega,
              pow_mul, pow_mul, neg_one_sq, one_pow]
            simp
          · rw [show p - k = 2 * ((p - k) / 2) + 1 by omega,
              show k - 1 = 2 * ((k - 1) / 2) + 1 by omega,
              pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow]
            simp
        rw [hpar]
        have hsq : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc
          ((-3 : ZMod p) ^ k / (k : ZMod p))
            = (-3 : ZMod p) ^ k * ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1)) / (k : ZMod p) := by
              rw [hsq, mul_one]
          _ = (-3 : ZMod p) ^ k * (-1 : ZMod p) ^ (k - 1) * ((-1 : ZMod p) ^ (k - 1) / (k : ZMod p)) := by
              ring
    _ = 3 * (qp p 3 : ZMod p) - 4 * (2 * (qp p 2 : ZMod p)) := hzmod.symm
    _ = 3 * (qp p 3 : ZMod p) - 8 * (qp p 2 : ZMod p) := by ring

lemma sum_inv_neg3_pow_div_k_mod_p (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p / 2), ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹ =
      (qp p 3 : ZMod p) - 2 * (qp p 2 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  have hp_odd : p = 2 * (p / 2) + 1 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have hneg3 : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3
  have hflt : (-3 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hneg3
  have hunion : Finset.Icc 1 (p - 1) =
      Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have htail : ∑ k ∈ Finset.Icc (p / 2 + 1) (p - 1), ((-3 : ZMod p) ^ k / (k : ZMod p)) =
      3 * ∑ j ∈ Finset.Icc 1 (p / 2), ((j : ZMod p) * (-3 : ZMod p) ^ j)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
      have hjk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      have hpow : (-3 : ZMod p) ^ k * (-3 : ZMod p) ^ (p - k) = -3 := by
        rw [← pow_add, show k + (p - k) = (p - 1) + 1 by omega, pow_succ, hflt, one_mul]
      have hpow_ne : (-3 : ZMod p) ^ (p - k) ≠ 0 := pow_ne_zero _ hneg3
      have hterm : (-3 : ZMod p) ^ k = -3 * ((-3 : ZMod p) ^ (p - k))⁻¹ := by
        apply mul_right_cancel₀ hpow_ne
        rw [hpow, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]
      rw [hjk, hterm, div_eq_mul_inv, mul_inv, inv_neg]
      ring
  have hgran := granville_neg3 p hp3
  rw [hunion, Finset.sum_union hdisj, sum_neg3_pow_div_k_mod_p p hp3, htail] at hgran
  have h3mul : 3 * ∑ j ∈ Finset.Icc 1 (p / 2), ((j : ZMod p) * (-3 : ZMod p) ^ j)⁻¹ =
      3 * ((qp p 3 : ZMod p) - 2 * (qp p 2 : ZMod p)) := by
    linear_combination hgran
  exact mul_left_cancel₀ h3 h3mul

private lemma centralBinom_dvd_of_half_lt {p k : ℕ} (hp : p.Prime) (hpk : p / 2 < k) (hkp : k < p) :
    p ∣ (2 * k).choose k := by
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  exact hp.dvd_choose hkp (by omega : 2 * k - k < p) (by omega : p ≤ 2 * k)

private lemma centralBinom_eq_neg4_pow_mul_half_choose {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (k : ℕ) (hk : k ≤ p / 2) :
    ((2 * k).choose k : ZMod p) = (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (by omega)
    have hk1_nz : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
    apply mul_left_cancel₀ hk1_nz
    have hlhs := congr_arg (Nat.cast (R := ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    simp only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hlhs
    norm_num at hlhs
    have hrhs := congr_arg (Nat.cast (R := ZMod p)) (Nat.choose_succ_right_eq (p / 2) k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hrhs
    have hsub : ((p / 2 - k : ℕ) : ZMod p) = ((p / 2 : ℕ) : ZMod p) - (k : ZMod p) :=
      Nat.cast_sub (by omega : k ≤ p / 2)
    have hp_half : (2 : ZMod p) * ((p / 2 : ℕ) : ZMod p) = -1 := by
      have h : 2 * (p / 2) + 1 = p := by omega
      have hz := congr_arg (Nat.cast (R := ZMod p)) h
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod p) = 2 from rfl,
        Nat.cast_one, ZMod.natCast_self] at hz
      linear_combination hz
    calc
      ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)
        = ((k : ZMod p) + 1) * ((2 * (k + 1)).choose (k + 1) : ZMod p) := by push_cast; rfl
      _ = 2 * (2 * (k : ZMod p) + 1) * ((2 * k).choose k : ZMod p) := hlhs
      _ = 2 * (2 * (k : ZMod p) + 1) * ((-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p)) := by
          rw [ihk]
      _ = (-4 : ZMod p) ^ (k + 1) * ((((p / 2 : ℕ) : ZMod p) - (k : ZMod p)) * ((p / 2).choose k : ZMod p)) := by
          rw [pow_succ]; linear_combination (2 * (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p)) * hp_half
      _ = (-4 : ZMod p) ^ (k + 1) * (((p / 2).choose (k + 1) : ZMod p) * ((k : ZMod p) + 1)) := by
          rw [← hsub, hrhs]; ring
      _ = ((k + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (k + 1) * ((p / 2).choose (k + 1) : ZMod p)) := by
          push_cast; ring

private lemma sum_neg4_div_k_choose_zmod {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : n < p) :
    ∑ k ∈ Finset.Icc 1 n, ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose k : ZMod p) =
      (∑ k ∈ Finset.Icc 1 n, (-3 : ZMod p) ^ k / (k : ZMod p)) - Hmod p n := by
  induction n with
  | zero => simp [Hmod]
  | succ n ih =>
    have ihn := ih (by omega)
    have hn1_nz : ((n + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) hn
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_pascal : ∑ k ∈ Finset.Icc 1 (n + 1),
        ((-4 : ZMod p) ^ k / (k : ZMod p)) * ((n + 1).choose k : ZMod p) =
        (∑ k ∈ Finset.Icc 1 (n + 1), ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose k : ZMod p)) +
        ∑ k ∈ Finset.Icc 1 (n + 1), ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose (k - 1) : ZMod p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hpasc : (n + 1).choose k = n.choose k + n.choose (k - 1) := by
        cases k with
        | zero => omega
        | succ k => simp [Nat.choose_succ_succ, add_comm]
      rw [hpasc]
      push_cast
      ring
    have hs1 : ∑ k ∈ Finset.Icc 1 (n + 1), ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose k : ZMod p) =
        ∑ k ∈ Finset.Icc 1 n, ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose k : ZMod p) := by
      rw [hIcc, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, zero_add]
    have hs2 : ∑ k ∈ Finset.Icc 1 (n + 1), ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose (k - 1) : ZMod p) =
        ((-3 : ZMod p) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ZMod p) := by
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose (k - 1) : ZMod p) =
          ((n + 1 : ℕ) : ZMod p)⁻¹ * ((-4 : ZMod p) ^ k * ((n + 1).choose k : ZMod p)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkz : (k : ZMod p) ≠ 0 := zmod_ne_zero_of_lt hk.1 (by omega)
        have hmul := Nat.add_one_mul_choose_eq n (k - 1)
        rw [show k - 1 + 1 = k by omega] at hmul
        have hmul_z : ((n + 1 : ℕ) : ZMod p) * (n.choose (k - 1) : ZMod p) =
            ((n + 1).choose k : ZMod p) * (k : ZMod p) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hmul]
        field_simp [hn1_nz, hkz]
        linear_combination (-4 : ZMod p) ^ k * hmul_z
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hpow : ∑ k ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) =
          (-3 : ZMod p) ^ (n + 1) - 1 := by
        have hadd := add_pow (-4 : ZMod p) 1 (n + 1)
        have hr : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [show (-4 + 1 : ZMod p) = -3 by norm_num, hr, Finset.sum_insert (by simp)] at hadd
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hadd
        linear_combination -hadd
      rw [hpow, div_eq_mul_inv, mul_comm]
    have hrhs1 : ∑ k ∈ Finset.Icc 1 (n + 1), (-3 : ZMod p) ^ k / (k : ZMod p) =
        ((-3 : ZMod p) ^ (n + 1) / ((n + 1 : ℕ) : ZMod p)) +
          ∑ k ∈ Finset.Icc 1 n, (-3 : ZMod p) ^ k / (k : ZMod p) := by
      rw [hIcc, Finset.sum_insert (by simp)]
    have hrhs2 : Hmod p (n + 1) = ((n + 1 : ℕ) : ZMod p)⁻¹ + Hmod p n := by
      rw [Hmod, hIcc, Finset.sum_insert (by simp), Hmod]
    rw [h_pascal, hs1, ihn, hs2, hrhs1, hrhs2]
    ring

lemma sum_centralBinom_div_k_mod_p (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), (((2 * k).choose k : ZMod p) / (k : ZMod p)) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  have hp_odd : p = 2 * (p / 2) + 1 := by omega
  have hunion : Finset.Icc 1 (p - 1) =
      Finset.Icc 1 (p / 2) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Icc (p / 2 + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hzero : ∑ k ∈ Finset.Icc (p / 2 + 1) (p - 1), (((2 * k).choose k : ZMod p) / (k : ZMod p)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hd := centralBinom_dvd_of_half_lt hp (k := k) (by omega) (by omega)
    have hz : ((2 * k).choose k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hz, zero_div]
  rw [hunion, Finset.sum_union hdisj, hzero, add_zero]
  calc
    ∑ k ∈ Finset.Icc 1 (p / 2), (((2 * k).choose k : ZMod p) / (k : ZMod p))
      = ∑ k ∈ Finset.Icc 1 (p / 2),
          ((-4 : ZMod p) ^ k / (k : ZMod p)) * ((p / 2).choose k : ZMod p) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [centralBinom_eq_neg4_pow_mul_half_choose hp3 k hk.2]
        ring
    _ = (∑ k ∈ Finset.Icc 1 (p / 2), (-3 : ZMod p) ^ k / (k : ZMod p)) - Hmod p (p / 2) :=
        sum_neg4_div_k_choose_zmod (p / 2) (by omega)
    _ = 0 := by rw [sum_neg3_pow_div_k_mod_p p hp3, lehmer_half p hp3, sub_self]

private lemma catalan_p_sub_one_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    (catalan (p - 1) : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hcat : p * catalan (p - 1) = (2 * (p - 1)).choose (p - 1) := by
    have h := succ_mul_catalan_eq_centralBinom (p - 1)
    rw [Nat.centralBinom_eq_two_mul_choose, show p - 1 + 1 = p by omega] at h
    exact h
  have hmul : (2 * p - 1) * (2 * (p - 1)).choose (p - 1) = (2 * p - 1).choose p * p := by
    have h := Nat.add_one_mul_choose_eq (2 * p - 2) (p - 1)
    rw [show 2 * p - 2 + 1 = 2 * p - 1 by omega, show p - 1 + 1 = p by omega,
      ← show 2 * (p - 1) = 2 * p - 2 by omega] at h
    exact h
  have hsymm : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) :=
    Nat.choose_symm_of_eq_add (by omega : 2 * p - 1 = p + (p - 1))
  have hid : (2 * p - 1) * catalan (p - 1) = (2 * p - 1).choose (p - 1) := by
    apply mul_left_cancel₀ hp.ne_zero
    calc
      p * ((2 * p - 1) * catalan (p - 1)) = (2 * p - 1) * (p * catalan (p - 1)) := by ring
      _ = (2 * p - 1) * (2 * (p - 1)).choose (p - 1) := by rw [hcat]
      _ = (2 * p - 1).choose p * p := hmul
      _ = p * (2 * p - 1).choose (p - 1) := by rw [hsymm, mul_comm]
  have hbab := babbage_choose_two_p_sub_one p hp hp3
  have hbab_p : ((2 * p - 1).choose (p - 1) : ZMod p) = 1 := by
    rw [Int.modEq_iff_dvd] at hbab
    have h1 : (p : ℤ) ∣ 1 - ((2 * p - 1).choose (p - 1) : ℤ) :=
      dvd_trans ⟨(p : ℤ), sq (p : ℤ)⟩ hbab
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    simpa using h1
  have hz := congr_arg (Nat.cast (R := ZMod p)) hid
  rw [Nat.cast_mul, hbab_p] at hz
  have h2p : ((2 * p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, ZMod.natCast_self]
    norm_num
  rw [h2p] at hz
  linear_combination -hz

lemma sum_centralBinom_div_succ_sq_mod_p (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.range (p - 1), (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have hterm : ∀ k ∈ Finset.range (p - 1),
      2 * (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      4 * (catalan k : ZMod p) - ((2 * (k + 1)).choose (k + 1) : ZMod p) / ((k + 1 : ℕ) : ZMod p) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
    have hcat := congr_arg (Nat.cast (R := ZMod p)) (succ_mul_catalan_eq_centralBinom k)
    simp only [Nat.centralBinom_eq_two_mul_choose] at hcat
    push_cast at hcat
    have hsucc := congr_arg (Nat.cast (R := ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    simp only [Nat.centralBinom_eq_two_mul_choose] at hsucc
    push_cast at hsucc
    field_simp [hk1]
    push_cast
    linear_combination hsucc - 4 * ((k : ZMod p) + 1) * hcat
  have hsum2 :
      2 * ∑ k ∈ Finset.range (p - 1), (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      4 * ∑ k ∈ Finset.range (p - 1), (catalan k : ZMod p) -
      ∑ k ∈ Finset.range (p - 1), ((2 * (k + 1)).choose (k + 1) : ZMod p) / ((k + 1 : ℕ) : ZMod p) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.mul_sum]
  have hshift :
      ∑ k ∈ Finset.range (p - 1), ((2 * (k + 1)).choose (k + 1) : ZMod p) / ((k + 1 : ℕ) : ZMod p) =
      ∑ j ∈ Finset.Icc 1 (p - 1), ((2 * j).choose j : ZMod p) / (j : ZMod p) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  have hcat_sum : 2 * ∑ k ∈ Finset.range p, (catalan k : ZMod p) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1 := by
    have hmod := sum_catalan_mod_sq p hp hp3
    rw [Int.modEq_iff_dvd] at hmod
    have h1 : (p : ℤ) ∣ (3 * jacobiSym (p : ℤ) 3 - 1) - 2 * ∑ k ∈ Finset.range p, (catalan k : ℤ) :=
      dvd_trans ⟨(p : ℤ), sq (p : ℤ)⟩ hmod
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    push_cast at h1
    exact h1
  have hsplit : ∑ k ∈ Finset.range p, (catalan k : ZMod p) =
      (∑ k ∈ Finset.range (p - 1), (catalan k : ZMod p)) + (catalan (p - 1) : ZMod p) := by
    have hr : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hr, Finset.sum_insert (by simp), add_comm]
  rw [hshift, sum_centralBinom_div_k_mod_p p hp3, sub_zero] at hsum2
  rw [hsplit, catalan_p_sub_one_zmod p hp3] at hcat_sum
  have h2sum : 2 * ∑ k ∈ Finset.range (p - 1),
      (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      2 * (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) := by
    linear_combination hsum2 + 2 * hcat_sum
  exact mul_left_cancel₀ h2 h2sum

private lemma sum_neg4_choose_H_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (n : ℕ) (hn : n < p) :
    ∑ k ∈ Finset.range (n + 1), (-4 : ZMod p) ^ k * (n.choose k : ZMod p) * Hmod p k =
      (-3 : ZMod p) ^ n *
        (Hmod p n - ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹) := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have hneg3 : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3
  let A : ℕ → ZMod p := fun m =>
    ∑ k ∈ Finset.range (m + 1), (-4 : ZMod p) ^ k * (m.choose k : ZMod p) * Hmod p k
  let B : ℕ → ZMod p := fun m =>
    (-3 : ZMod p) ^ m *
      (Hmod p m - ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹)
  change A n = B n
  induction n with
  | zero => simp [A, B, Hmod]
  | succ n ih =>
    have ihn := ih (by omega)
    have hn1_nz : ((n + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) hn
    have hA_step : A (n + 1) + 3 * A n = ((-3 : ZMod p) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ZMod p) := by
      have hr : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : Hmod p 0 = 0 := by simp [Hmod]
      have hA_split : A (n + 1) =
          (∑ k ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ k * (n.choose k : ZMod p) * Hmod p k) +
          ∑ k ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ k * (n.choose (k - 1) : ZMod p) * Hmod p k := by
        dsimp [A]
        rw [hr, Finset.sum_insert (by simp), h0, mul_zero, zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hpasc : (n + 1).choose k = n.choose k + n.choose (k - 1) := by
          cases k with
          | zero => omega
          | succ k => simp [Nat.choose_succ_succ, add_comm]
        rw [hpasc]
        push_cast
        ring
      have hpart1 : ∑ k ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ k * (n.choose k : ZMod p) * Hmod p k = A n := by
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, mul_zero, zero_mul, zero_add]
        dsimp [A]
        have hrn : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrn, Finset.sum_insert (by simp), h0, mul_zero, zero_add]
      have hpart2 : ∑ k ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ k * (n.choose (k - 1) : ZMod p) * Hmod p k =
          -4 * A n + ((-3 : ZMod p) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ZMod p) := by
        have hshift :
            ∑ k ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ k * (n.choose (k - 1) : ZMod p) * Hmod p k =
            ∑ j ∈ Finset.range (n + 1), (-4 : ZMod p) ^ (j + 1) * (n.choose j : ZMod p) * Hmod p (j + 1) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]
        rw [hshift]
        have hH_succ : ∀ j : ℕ, Hmod p (j + 1) = Hmod p j + ((j + 1 : ℕ) : ZMod p)⁻¹ := fun j => by
          have : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [Hmod, Hmod, this, Finset.sum_insert (by simp), add_comm]
        have hsplit2 :
            ∑ j ∈ Finset.range (n + 1), (-4 : ZMod p) ^ (j + 1) * (n.choose j : ZMod p) * Hmod p (j + 1) =
            -4 * A n + ∑ j ∈ Finset.range (n + 1),
              (-4 : ZMod p) ^ (j + 1) * (n.choose j : ZMod p) * ((j + 1 : ℕ) : ZMod p)⁻¹ := by
          simp_rw [hH_succ, mul_add, Finset.sum_add_distrib]
          congr 1
          dsimp [A]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ]; ring
        rw [hsplit2]
        congr 1
        have hterm : ∀ j ∈ Finset.range (n + 1),
            (-4 : ZMod p) ^ (j + 1) * (n.choose j : ZMod p) * ((j + 1 : ℕ) : ZMod p)⁻¹ =
            ((n + 1 : ℕ) : ZMod p)⁻¹ * ((-4 : ZMod p) ^ (j + 1) * ((n + 1).choose (j + 1) : ZMod p)) := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hj1_nz : ((j + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
          have hmul := congr_arg (Nat.cast (R := ZMod p)) (Nat.add_one_mul_choose_eq n j)
          push_cast at hmul
          field_simp [hn1_nz, hj1_nz]
          push_cast
          linear_combination (-4 : ZMod p) ^ (j + 1) * hmul
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hbin : ∑ j ∈ Finset.range (n + 1), (-4 : ZMod p) ^ (j + 1) * ((n + 1).choose (j + 1) : ZMod p) =
            (-3 : ZMod p) ^ (n + 1) - 1 := by
          have h := add_pow (-4 : ZMod p) 1 (n + 1)
          rw [Finset.sum_range_succ'] at h
          simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
          rw [show (-4 + 1 : ZMod p) = -3 by norm_num] at h
          linear_combination -h
        rw [hbin, div_eq_mul_inv, mul_comm]
      rw [hA_split, hpart1, hpart2]
      ring
    have hB_step : B (n + 1) + 3 * B n = ((-3 : ZMod p) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ZMod p) := by
      dsimp [B]
      have hH_succ : Hmod p (n + 1) = Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹ := by
        have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Hmod, Hmod, this, Finset.sum_insert (by simp), add_comm]
      have hS_succ : ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹ =
          ((n + 1 : ℕ) : ZMod p)⁻¹ * ((-3 : ZMod p) ^ (n + 1))⁻¹ +
            ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹ := by
        have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp), mul_inv]
      rw [hH_succ, hS_succ]
      have hpow_nz : (-3 : ZMod p) ^ (n + 1) ≠ 0 := pow_ne_zero _ hneg3
      calc
        (-3 : ZMod p) ^ (n + 1) *
            (Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹ -
              (((n + 1 : ℕ) : ZMod p)⁻¹ * ((-3 : ZMod p) ^ (n + 1))⁻¹ +
                ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹)) +
          3 * ((-3 : ZMod p) ^ n *
            (Hmod p n - ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹))
          = ((-3 : ZMod p) ^ (n + 1) + 3 * (-3 : ZMod p) ^ n) *
              (Hmod p n - ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹) +
            ((-3 : ZMod p) ^ (n + 1) * ((n + 1 : ℕ) : ZMod p)⁻¹ -
              (((n + 1 : ℕ) : ZMod p)⁻¹ * ((-3 : ZMod p) ^ (n + 1) * ((-3 : ZMod p) ^ (n + 1))⁻¹))) := by
            ring
        _ = 0 + ((-3 : ZMod p) ^ (n + 1) * ((n + 1 : ℕ) : ZMod p)⁻¹ - ((n + 1 : ℕ) : ZMod p)⁻¹ * 1) := by
            rw [show (-3 : ZMod p) ^ (n + 1) + 3 * (-3 : ZMod p) ^ n = 0 by rw [pow_succ]; ring,
              zero_mul, mul_inv_cancel₀ hpow_nz]
        _ = ((-3 : ZMod p) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ZMod p) := by
            rw [div_eq_mul_inv]; ring
    linear_combination hA_step - hB_step - 3 * ihn

private lemma neg3_pow_half_eq_jacobiSym (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    (-3 : ZMod p) ^ (p / 2) = (jacobiSym (p : ℤ) 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (prime_gt_three_props hp hp3).1
  have h_leg := (legendreSym.eq_pow p (-3)).symm
  have hcast : ((-3 : ℤ) : ZMod p) = -3 := by norm_num
  rw [hcast] at h_leg
  rw [h_leg, jacobiSym.legendreSym.to_jacobiSym, show (-3 : ℤ) = -1 * 3 by norm_num,
    jacobiSym.mul_left, jacobiSym.at_neg_one hodd,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hodd),
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    jacobiSym.quadratic_reciprocity (by decide : Odd 3) hodd]
  have h32 : 3 / 2 = 1 := by decide
  rw [h32, one_mul]
  push_cast
  have hsq : (-1 : ZMod p) ^ (p / 2) * (-1 : ZMod p) ^ (p / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (jacobiSym (p : ℤ) 3 : ZMod p) * hsq

lemma sum_centralBinom_mul_H_mod_p (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.range p, ((2 * k).choose k : ZMod p) * Hmod p k =
      -(jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  have hp_odd : p = 2 * (p / 2) + 1 := by omega
  have hunion : Finset.range p = Finset.range (p / 2 + 1) ∪ Finset.Icc (p / 2 + 1) (p - 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (p / 2 + 1)) (Finset.Icc (p / 2 + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hzero : ∑ k ∈ Finset.Icc (p / 2 + 1) (p - 1), ((2 * k).choose k : ZMod p) * Hmod p k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hd := centralBinom_dvd_of_half_lt hp (k := k) (by omega) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
  rw [hunion, Finset.sum_union hdisj, hzero, add_zero]
  have hcongr : ∑ k ∈ Finset.range (p / 2 + 1), ((2 * k).choose k : ZMod p) * Hmod p k =
      ∑ k ∈ Finset.range (p / 2 + 1), (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p) * Hmod p k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [centralBinom_eq_neg4_pow_mul_half_choose hp3 k (by omega)]
  rw [hcongr, sum_neg4_choose_H_zmod hp3 (p / 2) (by omega),
    neg3_pow_half_eq_jacobiSym p hp3, lehmer_half p hp3, sum_inv_neg3_pow_div_k_mod_p p hp3]
  ring

private lemma sum_neg4_choose_div_succ_H_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (n : ℕ) (hn : n + 1 < p) :
    4 * ((n : ZMod p) + 1) *
      ∑ k ∈ Finset.range (n + 1),
        ((-4 : ZMod p) ^ k / ((k + 1 : ℕ) : ZMod p)) * (n.choose k : ZMod p) * Hmod p k =
      3 * (∑ k ∈ Finset.range (n + 1), (-4 : ZMod p) ^ k * (n.choose k : ZMod p) * Hmod p k) +
      ∑ k ∈ Finset.Icc 1 n, ((-4 : ZMod p) ^ k / (k : ZMod p)) * (n.choose k : ZMod p) := by
  have hn1_nz : ((n + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) hn
  have hterm : ∀ k ∈ Finset.range (n + 1),
      4 * ((n : ZMod p) + 1) *
        (((-4 : ZMod p) ^ k / ((k + 1 : ℕ) : ZMod p)) * (n.choose k : ZMod p) * Hmod p k) =
      -((-4 : ZMod p) ^ (k + 1) * ((n + 1).choose (k + 1) : ZMod p) * Hmod p k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1_nz : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
    have hmul := congr_arg (Nat.cast (R := ZMod p)) (Nat.add_one_mul_choose_eq n k)
    push_cast at hmul
    field_simp [hk1_nz]
    push_cast
    rw [pow_succ]
    linear_combination 4 * (-4 : ZMod p) ^ k * Hmod p k * hmul
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
        -((-4 : ZMod p) ^ (k + 1) * ((n + 1).choose (k + 1) : ZMod p) * Hmod p k) =
      -∑ j ∈ Finset.Icc 1 (n + 1),
        (-4 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) * (Hmod p j - (j : ZMod p)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have hH : Hmod p (k + 1) - ((k + 1 : ℕ) : ZMod p)⁻¹ = Hmod p k := by
        have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Hmod, Hmod, this, Finset.sum_insert (by simp)]
        ring
      rw [hH]
  rw [hshift]
  have hsplit :
      -∑ j ∈ Finset.Icc 1 (n + 1),
        (-4 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) * (Hmod p j - (j : ZMod p)⁻¹) =
      -(∑ j ∈ Finset.range (n + 2), (-4 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) * Hmod p j) +
      ∑ j ∈ Finset.Icc 1 (n + 1), ((-4 : ZMod p) ^ j / (j : ZMod p)) * ((n + 1).choose j : ZMod p) := by
    have h1 : ∑ j ∈ Finset.range (n + 2), (-4 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) * Hmod p j =
        ∑ j ∈ Finset.Icc 1 (n + 1), (-4 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) * Hmod p j := by
      have hr : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : Hmod p 0 = 0 := by simp [Hmod]
      rw [hr, Finset.sum_insert (by simp), h0, mul_zero, zero_add]
    rw [h1, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv]
    ring
  rw [hsplit, sum_neg4_choose_H_zmod hp3 (n + 1) hn, sum_neg4_choose_H_zmod hp3 n (by omega),
    sum_neg4_div_k_choose_zmod (n + 1) hn, sum_neg4_div_k_choose_zmod n (by omega)]
  have hH_succ : Hmod p (n + 1) = Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹ := by
    have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Hmod, Hmod, this, Finset.sum_insert (by simp), add_comm]
  have hS3_succ : ∑ k ∈ Finset.Icc 1 (n + 1), (-3 : ZMod p) ^ k / (k : ZMod p) =
      (-3 : ZMod p) ^ (n + 1) / ((n + 1 : ℕ) : ZMod p) +
        ∑ k ∈ Finset.Icc 1 n, (-3 : ZMod p) ^ k / (k : ZMod p) := by
    have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
  have hSinv_succ : ∑ k ∈ Finset.Icc 1 (n + 1), ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹ =
      ((n + 1 : ℕ) : ZMod p)⁻¹ * ((-3 : ZMod p) ^ (n + 1))⁻¹ +
        ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹ := by
    have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), mul_inv]
  have hneg3 : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr (zmod_three_ne_zero hp3)
  have hpow_nz : (-3 : ZMod p) ^ (n + 1) ≠ 0 := pow_ne_zero _ hneg3
  rw [hH_succ, hS3_succ, hSinv_succ]
  set S3 := ∑ k ∈ Finset.Icc 1 n, (-3 : ZMod p) ^ k / (k : ZMod p)
  set Sinv := ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p) * (-3 : ZMod p) ^ k)⁻¹
  have hpow_cancel : (-3 : ZMod p) ^ (n + 1) * ((-3 : ZMod p) ^ (n + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ hpow_nz
  have hpow_succ : (-3 : ZMod p) ^ (n + 1) = -3 * (-3 : ZMod p) ^ n := by
    rw [pow_succ']
  calc
    -((-3 : ZMod p) ^ (n + 1) *
        (Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹ -
          (((n + 1 : ℕ) : ZMod p)⁻¹ * ((-3 : ZMod p) ^ (n + 1))⁻¹ + Sinv))) +
      ((-3 : ZMod p) ^ (n + 1) / ((n + 1 : ℕ) : ZMod p) + S3 -
        (Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹))
      = -((-3 : ZMod p) ^ (n + 1) * (Hmod p n - Sinv)) -
          (-3 : ZMod p) ^ (n + 1) * ((n + 1 : ℕ) : ZMod p)⁻¹ +
          ((n + 1 : ℕ) : ZMod p)⁻¹ * ((-3 : ZMod p) ^ (n + 1) * ((-3 : ZMod p) ^ (n + 1))⁻¹) +
          (-3 : ZMod p) ^ (n + 1) * ((n + 1 : ℕ) : ZMod p)⁻¹ + S3 - Hmod p n -
          ((n + 1 : ℕ) : ZMod p)⁻¹ := by
        rw [div_eq_mul_inv]; ring
    _ = 3 * ((-3 : ZMod p) ^ n * (Hmod p n - Sinv)) + (S3 - Hmod p n) := by
        rw [hpow_cancel, mul_one, hpow_succ]; ring

lemma sum_catalan_mul_H_mod_p (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Finset.range p, (catalan k : ZMod p) * Hmod p k =
      -(3 : ZMod p) / 2 * (jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := (prime_gt_three_props hp hp3).2.2.1
  have hp_odd : p = 2 * (p / 2) + 1 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero (by omega)
  have hsplit_top : ∑ k ∈ Finset.range p, (catalan k : ZMod p) * Hmod p k =
      ∑ k ∈ Finset.range (p - 1), (catalan k : ZMod p) * Hmod p k := by
    have hr : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hr, Finset.sum_insert (by simp), Hmod_p_sub_one p hp3, mul_zero, zero_add]
  have hunion : Finset.range (p - 1) =
      Finset.range (p / 2 + 1) ∪ Finset.Icc (p / 2 + 1) (p - 2) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (p / 2 + 1)) (Finset.Icc (p / 2 + 1) (p - 2)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hcat_eq : ∀ k < p - 1,
      (catalan k : ZMod p) = ((2 * k).choose k : ZMod p) / ((k + 1 : ℕ) : ZMod p) := by
    intro k hk
    have hk1_nz : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_lt (by omega) (by omega)
    have hcat := congr_arg (Nat.cast (R := ZMod p)) (succ_mul_catalan_eq_centralBinom k)
    simp only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul] at hcat
    field_simp [hk1_nz]
    linear_combination hcat
  have hzero : ∑ k ∈ Finset.Icc (p / 2 + 1) (p - 2), (catalan k : ZMod p) * Hmod p k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [hcat_eq k (by omega)]
    have hd := centralBinom_dvd_of_half_lt hp (k := k) (by omega) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_div, zero_mul]
  rw [hsplit_top, hunion, Finset.sum_union hdisj, hzero, add_zero]
  have hcongr : ∑ k ∈ Finset.range (p / 2 + 1), (catalan k : ZMod p) * Hmod p k =
      ∑ k ∈ Finset.range (p / 2 + 1),
        ((-4 : ZMod p) ^ k / ((k + 1 : ℕ) : ZMod p)) * ((p / 2).choose k : ZMod p) * Hmod p k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hcat_eq k (by omega), centralBinom_eq_neg4_pow_mul_half_choose hp3 k (by omega)]
    ring
  rw [hcongr]
  have hid := sum_neg4_choose_div_succ_H_zmod hp3 (p / 2) (by omega)
  have hcoeff : 4 * (((p / 2 : ℕ) : ZMod p) + 1) = 2 := by
    have hz := congr_arg (Nat.cast (R := ZMod p)) hp_odd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hz
    norm_num at hz
    linear_combination -2 * hz
  have hA : ∑ k ∈ Finset.range (p / 2 + 1),
      (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p) * Hmod p k =
      -(jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p) := by
    rw [sum_neg4_choose_H_zmod hp3 (p / 2) (by omega), neg3_pow_half_eq_jacobiSym p hp3,
      lehmer_half p hp3, sum_inv_neg3_pow_div_k_mod_p p hp3]
    ring
  have hS : ∑ k ∈ Finset.Icc 1 (p / 2),
      ((-4 : ZMod p) ^ k / (k : ZMod p)) * ((p / 2).choose k : ZMod p) = 0 := by
    rw [sum_neg4_div_k_choose_zmod (p / 2) (by omega), sum_neg3_pow_div_k_mod_p p hp3,
      lehmer_half p hp3, sub_self]
  rw [hcoeff, hA, hS, add_zero] at hid
  have hgoal : 2 * ∑ k ∈ Finset.range (p / 2 + 1),
      ((-4 : ZMod p) ^ k / ((k + 1 : ℕ) : ZMod p)) * ((p / 2).choose k : ZMod p) * Hmod p k =
      2 * (-(3 : ZMod p) / 2 * (jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p)) := by
    rw [hid]
    field_simp [h2]
  exact mul_left_cancel₀ h2 hgoal

end Mod2Lehmer

namespace Mod3Triple

open Finset BigOperators

def qp (p a : ℕ) : ℤ := ((a : ℤ) ^ (p - 1) - 1) / (p : ℤ)

def Rmod (p r : ℕ) : ZMod p :=
  ∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 6 = r), (m : ZMod p)⁻¹

def alphaMod (p k : ℕ) : ZMod p :=
  2 * (-1 : ZMod p) ^ k + if 3 ∣ (p - k) then 3 else 0

def betaMod (p i : ℕ) : ZMod p :=
  (-1 : ZMod p) ^ i * ((if 3 ∣ (p - i) then 3 else 0) - 1)

/-! ## Arithmetic and Finset helpers -/

private lemma prime_ge_five {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : 5 ≤ p := by
  by_cases hp4 : p = 4
  · subst hp4
    exfalso
    exact absurd (Fact.out : Nat.Prime 4) (by decide)
  · omega

private lemma prime_mod_six {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp : p.Prime := Fact.out
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  omega

private lemma natCast_ne_zero_of_pos_lt {p n : ℕ} (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
  exact Nat.not_le_of_lt hnp (Nat.le_of_dvd hn0 h)

private lemma two_ne_zero_zmod {p : ℕ} (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_pos_lt (p := p) (n := 2) (by omega) (by omega)

private lemma neg_one_pow_eq_ite {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma neg_one_pow_eq_of_mod_two {R : Type*} [Ring R] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  simp [neg_one_pow_eq_ite, h]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ]

private lemma sum_Icc_mul_sum_Icc {R : Type*} [CommRing R] (M : ℕ) (f g : ℕ → R) :
    ∑ k ∈ Finset.Icc 1 M, f k * ∑ i ∈ Finset.Icc 1 (k - 1), g i =
      ∑ i ∈ Finset.Icc 1 M, g i * ((∑ k ∈ Finset.Icc 1 M, f k) - ∑ k ∈ Finset.Icc 1 i, f k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), sub_self, mul_zero, add_zero]
    have hcongr : ∑ i ∈ Finset.Icc 1 M,
        g i * ((∑ k ∈ Finset.Icc 1 (M + 1), f k) - ∑ k ∈ Finset.Icc 1 i, f k) =
        (∑ i ∈ Finset.Icc 1 M, g i * ((∑ k ∈ Finset.Icc 1 M, f k) - ∑ k ∈ Finset.Icc 1 i, f k)) +
          f (M + 1) * ∑ i ∈ Finset.Icc 1 M, g i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
      ring
    exact hcongr.symm

private lemma three_dvd_sub_iff {p k : ℕ} (hkp : k ≤ p) :
    3 ∣ (p - k) ↔ k % 3 = p % 3 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-! ## Lemma 2.3 (Pan-Sun, b-15) -/

private lemma choose_mul_identity_int (i k : ℕ) (hi : 1 ≤ i) (hk : 1 ≤ k) :
    (k : ℤ) * ((2 * i).choose (i + k) : ℤ) =
      (i : ℤ) * (((2 * i - 1).choose (i + k - 1) : ℤ) - ((2 * i - 1).choose (i + k) : ℤ)) := by
  have h1 : (2 * i) * (2 * i - 1).choose (i + k - 1) = (i + k) * (2 * i).choose (i + k) := by
    have h := Nat.add_one_mul_choose_eq (2 * i - 1) (i + k - 1)
    rw [show (2 * i - 1) + 1 = 2 * i by omega, show (i + k - 1) + 1 = i + k by omega] at h
    linarith
  have h2 : (2 * i).choose (i + k) =
      (2 * i - 1).choose (i + k - 1) + (2 * i - 1).choose (i + k) :=
    Nat.choose_eq_choose_pred_add (by omega) (by omega)
  have h1z : (2 * (i : ℤ)) * ((2 * i - 1).choose (i + k - 1) : ℤ) =
      ((i : ℤ) + (k : ℤ)) * ((2 * i).choose (i + k) : ℤ) := by exact_mod_cast h1
  have h2z : ((2 * i).choose (i + k) : ℤ) =
      ((2 * i - 1).choose (i + k - 1) : ℤ) + ((2 * i - 1).choose (i + k) : ℤ) := by
    exact_mod_cast h2
  linear_combination -h1z - (i : ℤ) * h2z

private def w3 (j : ℕ) : ℤ := if j % 3 = 2 then -2 else 1

private lemma w3_recurrence (s : ℕ) (hs : 1 ≤ s) :
    w3 (s + 1) + 2 * w3 s + w3 (s - 1) = w3 s := by
  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have ha : (s + 1) % 3 = 1 := by omega
    have hb : (s - 1) % 3 = 2 := by omega
    simp [w3, h, ha, hb]
  · have ha : (s + 1) % 3 = 2 := by omega
    have hb : (s - 1) % 3 = 0 := by omega
    simp [w3, h, ha, hb]
  · have ha : (s + 1) % 3 = 0 := by omega
    have hb : (s - 1) % 3 = 1 := by omega
    simp [w3, h, ha, hb]

private lemma choose_two_mul_add_one (n r : ℕ) (hn : 1 ≤ n) :
    ((2 * n + 1).choose r : ℤ) =
      ((2 * n - 1).choose r : ℤ) +
        (if 1 ≤ r then 2 * ((2 * n - 1).choose (r - 1) : ℤ) else 0) +
        (if 2 ≤ r then ((2 * n - 1).choose (r - 2) : ℤ) else 0) := by
  rcases r with _ | _ | r
  · simp
  · have h : (2 * n + 1).choose 1 =
        (2 * n - 1).choose 1 + 2 * (2 * n - 1).choose 0 := by
      simp [Nat.choose_one_right]
      omega
    exact_mod_cast h
  · have h : (2 * n + 1).choose (r + 2) =
        (2 * n - 1).choose (r + 2) + 2 * (2 * n - 1).choose (r + 1) +
          (2 * n - 1).choose r := by
      have p1 : (2 * n + 1).choose (r + 2) = (2 * n).choose (r + 1) + (2 * n).choose (r + 2) :=
        Nat.choose_succ_succ (2 * n) (r + 1)
      have p2 : (2 * n).choose (r + 1) = (2 * n - 1).choose r + (2 * n - 1).choose (r + 1) :=
        Nat.choose_eq_choose_pred_add (by omega) (by omega)
      have p3 : (2 * n).choose (r + 2) = (2 * n - 1).choose (r + 1) + (2 * n - 1).choose (r + 2) :=
        Nat.choose_eq_choose_pred_add (by omega) (by omega)
      omega
    have h1 : 1 ≤ r + 1 + 1 := by omega
    have h2 : 2 ≤ r + 1 + 1 := by omega
    simp only [h1, h2, ↓reduceIte, show r + 1 + 1 - 1 = r + 1 by omega,
      show r + 1 + 1 - 2 = r by omega]
    exact_mod_cast h

private lemma sum_Icc_w3_eq_sum_range (m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.Icc 1 m, f (m - j) * w3 j =
      ∑ r ∈ Finset.range m, f r * w3 (m - r) := by
  rw [sum_Icc_one_eq_sum_range]
  have hcongr : ∑ j ∈ Finset.range m, f (m - (j + 1)) * w3 (j + 1) =
      ∑ j ∈ Finset.range m, f (m - 1 - j) * w3 (m - (m - 1 - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show m - (j + 1) = m - 1 - j by omega, show m - (m - 1 - j) = j + 1 by omega]
  rw [hcongr]
  exact Finset.sum_range_reflect (fun r => f r * w3 (m - r)) m

private lemma pan_sun_sum_int (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n - 1),
      (((2 * i - 1).choose (i + k - 1) : ℤ) - ((2 * i - 1).choose (i + k) : ℤ)) =
      ∑ j ∈ Finset.Icc 1 (n - k), ((2 * n - 1).choose (n - k - j) : ℤ) * w3 j := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hn1 : 1 ≤ n := by omega
      have hsucc_sub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsucc_sub, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1)]
      rw [show (n - 1) + 1 = n by omega, ih]
      rw [show n + 1 - k = (n - k) + 1 by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      rw [sum_Icc_w3_eq_sum_range (n - k) (fun r => ((2 * n - 1).choose r : ℤ)),
        sum_Icc_w3_eq_sum_range (n - k + 1) (fun r => ((2 * n + 1).choose r : ℤ))]
      generalize hM_eq : n - k = M at *
      let f : ℕ → ℤ := fun r => ((2 * n - 1).choose r : ℤ)
      have hsplit : ∑ r ∈ Finset.range (M + 1), ((2 * n + 1).choose r : ℤ) * w3 (M + 1 - r) =
          (∑ r ∈ Finset.range (M + 1), f r * w3 (M + 1 - r)) +
          (∑ r ∈ Finset.range (M + 1),
            (if 1 ≤ r then 2 * f (r - 1) else 0) * w3 (M + 1 - r)) +
          (∑ r ∈ Finset.range (M + 1),
            (if 2 ≤ r then f (r - 2) else 0) * w3 (M + 1 - r)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [choose_two_mul_add_one n r hn1]
        ring
      have hS2 : ∑ r ∈ Finset.range (M + 1),
          (if 1 ≤ r then 2 * f (r - 1) else 0) * w3 (M + 1 - r) =
          ∑ r ∈ Finset.range M, 2 * f r * w3 (M - r) := by
        rw [Finset.sum_range_succ']
        simp
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · rw [hM0] at hsplit hS2 ⊢
        have hnk : n = k := by omega
        have hL1 : (2 * n - 1).choose (n + k - 1) = 1 := by
          rw [show n + k - 1 = 2 * n - 1 by omega, Nat.choose_self]
        have hL2 : (2 * n - 1).choose (n + k) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [hL1, hL2, w3]
      · obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hMpos.ne'
        have hS3 : ∑ r ∈ Finset.range (M' + 2),
            (if 2 ≤ r then f (r - 2) else 0) * w3 (M' + 2 - r) =
            ∑ r ∈ Finset.range M', f r * w3 (M' - r) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.not_le_of_lt (by omega : 0 < 2), Nat.not_le_of_lt (by omega : 1 < 2),
            ↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          have h2le : 2 ≤ r + 2 := by omega
          simp only [h2le, ↓reduceIte]
          rw [show r + 2 - 2 = r by omega, show M' + 2 - (r + 1 + 1) = M' - r by omega]
        rw [hsplit, hS2, hS3]
        have hS1_expand : ∑ r ∈ Finset.range (M' + 2), f r * w3 (M' + 2 - r) =
            (∑ r ∈ Finset.range M', f r * w3 (M' + 2 - r)) +
              f M' * w3 2 + f (M' + 1) * w3 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp [show M' + 2 - M' = 2 by omega,
            show M' + 2 - (M' + 1) = 1 by omega, add_assoc]
        have hS2_expand : ∑ r ∈ Finset.range (M' + 1), 2 * f r * w3 (M' + 1 - r) =
            (∑ r ∈ Finset.range M', 2 * f r * w3 (M' + 1 - r)) + 2 * f M' * w3 1 := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
        rw [hS1_expand, hS2_expand]
        have hw_comb : ∑ r ∈ Finset.range M', f r * w3 (M' + 2 - r) +
            ∑ r ∈ Finset.range M', 2 * f r * w3 (M' + 1 - r) +
            ∑ r ∈ Finset.range M', f r * w3 (M' - r) =
            ∑ r ∈ Finset.range M', f r * w3 (M' + 1 - r) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hs : 1 ≤ M' + 1 - r := by omega
          have hrec := w3_recurrence (M' + 1 - r) hs
          rw [show M' + 1 - r + 1 = M' + 2 - r by omega,
            show M' + 1 - r - 1 = M' - r by omega] at hrec
          calc
            f r * w3 (M' + 2 - r) + 2 * f r * w3 (M' + 1 - r) + f r * w3 (M' - r)
                = f r * (w3 (M' + 2 - r) + 2 * w3 (M' + 1 - r) + w3 (M' - r)) := by ring
            _ = f r * w3 (M' + 1 - r) := by rw [hrec]
        have hRHS_split : ∑ r ∈ Finset.range (M' + 1), f r * w3 (M' + 1 - r) =
            (∑ r ∈ Finset.range M', f r * w3 (M' + 1 - r)) + f M' * w3 1 := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
        have hL1 : (2 * n - 1).choose (n + k - 1) = (2 * n - 1).choose (M' + 1) := by
          rw [← Nat.choose_symm (by omega : M' + 1 ≤ 2 * n - 1)]
          congr 1
          omega
        have hL2 : (2 * n - 1).choose (n + k) = (2 * n - 1).choose M' := by
          rw [← Nat.choose_symm (by omega : M' ≤ 2 * n - 1)]
          congr 1
          omega
        have hw12 : w3 1 = 1 ∧ w3 2 = -2 := by simp [w3]
        rw [hL1, hL2, hRHS_split]
        dsimp only [f] at hw_comb hS1_expand hS2_expand hRHS_split ⊢
        rw [hw12.1] at hS1_expand hS2_expand hRHS_split ⊢
        rw [hw12.2] at hS1_expand ⊢
        linarith [hw_comb]
    · have hzero1 : ∀ i ∈ Finset.Icc 1 (n + 1 - 1),
          (((2 * i - 1).choose (i + k - 1) : ℤ) - ((2 * i - 1).choose (i + k) : ℤ)) = 0 := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have ha : (2 * i - 1).choose (i + k - 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have hb : (2 * i - 1).choose (i + k) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [ha, hb]
      rw [Finset.sum_eq_zero hzero1, show n + 1 - k = 0 by omega]
      simp

private lemma factorial_ne_zero_zmod {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : m < p) :
    ((Nat.factorial m : ℕ) : ZMod p) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (natCast_ne_zero_of_pos_lt (by omega) hm) (ih (by omega))

private lemma descFactorial_two_mul_sub_one_zmod (p : ℕ) [Fact p.Prime]
    (m : ℕ) (hm : m ≤ p - 1) :
    (Nat.descFactorial (2 * p - 1) m : ZMod p) =
      (-1 : ZMod p) ^ m * ((Nat.factorial m : ℕ) : ZMod p) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega)]
    have hsub : ((2 * p - 1 - m : ℕ) : ZMod p) = (-1 : ZMod p) * ((m + 1 : ℕ) : ZMod p) := by
      have hcast : ((2 * p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show 2 * p - 1 - m + (m + 1) = 2 * p by omega,
          Nat.cast_mul, ZMod.natCast_self, mul_zero]
      linear_combination hcast
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma choose_two_mul_sub_one_zmod (p : ℕ) [Fact p.Prime]
    (m : ℕ) (hm : m ≤ p - 1) :
    ((2 * p - 1).choose m : ZMod p) = (-1 : ZMod p) ^ m := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hfac : ((Nat.factorial m : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod m (by omega)
  apply mul_left_cancel₀ hfac
  have hdesc : ((Nat.factorial m : ℕ) : ZMod p) * ((2 * p - 1).choose m : ZMod p) =
      (Nat.descFactorial (2 * p - 1) m : ZMod p) := by
    simpa [Nat.cast_mul] using
      congr_arg (Nat.cast : ℕ → ZMod p) (Nat.descFactorial_eq_factorial_mul_choose (2 * p - 1) m).symm
  rw [hdesc, descFactorial_two_mul_sub_one_zmod p m hm]
  ring

private lemma sum_alt_w3 (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (-1 : ℤ) ^ (M - j) * w3 j =
      2 * (-1 : ℤ) ^ (M + 1) + (if 3 ∣ M then 3 else 0) - 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hshift : ∑ j ∈ Finset.Icc 1 M, (-1 : ℤ) ^ (M + 1 - j) * w3 j =
        - ∑ j ∈ Finset.Icc 1 M, (-1 : ℤ) ^ (M - j) * w3 j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [show M + 1 - j = (M - j) + 1 by omega, pow_succ]
      ring
    rw [hshift, ih, Nat.sub_self, pow_zero, one_mul]
    have hdvd : ∀ x : ℕ, (if 3 ∣ x then (3 : ℤ) else 0) = if x % 3 = 0 then 3 else 0 := by
      intro x
      simp [Nat.dvd_iff_mod_eq_zero]
    rw [hdvd M, hdvd (M + 1), pow_succ (-1 : ℤ) (M + 1)]
    have hmod : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have ha : (M + 1) % 3 = 1 := by omega
      simp [w3, h, ha]
      ring
    · have ha : (M + 1) % 3 = 2 := by omega
      simp [w3, h, ha]
      ring
    · have ha : (M + 1) % 3 = 0 := by omega
      simp [w3, h, ha]
      ring

lemma pan_sun_b15 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    ∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p)) =
      (alphaMod p k - 1) / (k : ZMod p) := by
  have hk0 : (k : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hk1 (by omega)
  apply mul_left_cancel₀ hk0
  rw [mul_div_cancel₀ _ hk0, Finset.mul_sum]
  have hterm : ∑ i ∈ Finset.Icc 1 (p - 1),
      (k : ZMod p) * (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p)) =
      ∑ i ∈ Finset.Icc 1 (p - 1),
        ((((2 * i - 1).choose (i + k - 1) : ℤ) - ((2 * i - 1).choose (i + k) : ℤ) : ℤ) : ZMod p) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hi0 : (i : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hi.1 (by omega)
    have hid_z := congr_arg (Int.cast : ℤ → ZMod p) (choose_mul_identity_int i k hi.1 hk1)
    push_cast at hid_z
    rw [mul_div_assoc', hid_z, mul_div_cancel_left₀ _ hi0]
    push_cast
    rfl
  rw [hterm, ← Int.cast_sum, pan_sun_sum_int k hk1 p, Int.cast_sum]
  have hchoose : ∑ j ∈ Finset.Icc 1 (p - k),
      ((((2 * p - 1).choose (p - k - j) : ℤ) * w3 j : ℤ) : ZMod p) =
      ∑ j ∈ Finset.Icc 1 (p - k),
        (((-1 : ℤ) ^ (p - k - j) * w3 j : ℤ) : ZMod p) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    push_cast
    rw [choose_two_mul_sub_one_zmod p (p - k - j) (by omega)]
  rw [hchoose, ← Int.cast_sum, sum_alt_w3 (p - k)]
  push_cast
  have hp_odd : p % 2 = 1 := by
    rcases prime_mod_six hp3 with h | h <;> omega
  have hpow : (-1 : ZMod p) ^ (p - k + 1) = (-1 : ZMod p) ^ k :=
    neg_one_pow_eq_of_mod_two (by omega)
  rw [hpow, alphaMod]

/-! ## Lemma 2.4 (b-16) -/

private def fSeq (p k : ℕ) [Fact p.Prime] : ZMod p :=
  (-1 : ZMod p) ^ k *
    ∑ i ∈ Finset.range (p - 1), (((2 * i).choose (i + k) : ZMod p) / ((i + 1 : ℕ) : ZMod p))

private def gSeq (p k : ℕ) [Fact p.Prime] : ZMod p :=
  (-1 : ZMod p) ^ (k + 1) *
    ∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p))

private lemma fSeq_eq_Icc (p k : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hk1 : 1 ≤ k) :
    fSeq p k = (-1 : ZMod p) ^ k *
      ∑ i ∈ Finset.Icc 1 (p - 2), (((2 * i).choose (i + k) : ZMod p) / ((i + 1 : ℕ) : ZMod p)) := by
  rw [fSeq]
  congr 1
  have hsplit := Finset.sum_range_succ'
    (fun i => ((2 * i).choose (i + k) : ZMod p) / ((i + 1 : ℕ) : ZMod p)) (p - 2)
  rw [show (p - 2) + 1 = p - 1 by omega] at hsplit
  rw [hsplit]
  have h0 : ((2 * 0).choose (0 + k) : ZMod p) / ((0 + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.mul_zero, Nat.zero_add, Nat.choose_eq_zero_of_lt hk1]
    simp
  rw [h0, add_zero, sum_Icc_one_eq_sum_range]

private lemma choose_pascal_twice (i k : ℕ) (hk1 : 1 ≤ k) :
    (2 * (i + 1)).choose ((i + 1) + k) =
      (2 * i).choose (i + (k + 1)) + 2 * (2 * i).choose (i + k) + (2 * i).choose (i + (k - 1)) := by
  have p1 : (2 * i + 2).choose (i + k + 1) =
      (2 * i + 1).choose (i + k) + (2 * i + 1).choose (i + k + 1) :=
    Nat.choose_succ_succ (2 * i + 1) (i + k)
  have p2 : (2 * i + 1).choose (i + k) =
      (2 * i).choose (i + k - 1) + (2 * i).choose (i + k) :=
    Nat.choose_eq_choose_pred_add (by omega) (by omega)
  have p3 : (2 * i + 1).choose (i + k + 1) =
      (2 * i).choose (i + k) + (2 * i).choose (i + k + 1) :=
    Nat.choose_succ_succ (2 * i) (i + k)
  rw [show 2 * (i + 1) = 2 * i + 2 by omega, show (i + 1) + k = i + k + 1 by omega]
  rw [show i + (k + 1) = i + k + 1 by omega, show i + (k - 1) = i + k - 1 by omega]
  omega

private lemma fSeq_second_diff (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) :
    fSeq p (k + 1) - 2 * fSeq p k + fSeq p (k - 1) = gSeq p k := by
  have hpow1 : (-1 : ZMod p) ^ k = -(-1 : ZMod p) ^ (k + 1) := by
    rw [pow_succ]
    ring
  have hpow2 : (-1 : ZMod p) ^ (k - 1) = (-1 : ZMod p) ^ (k + 1) :=
    neg_one_pow_eq_of_mod_two (by omega)
  rw [fSeq, fSeq, fSeq, hpow1, hpow2]
  have hlhs : (-1 : ZMod p) ^ (k + 1) *
      ∑ i ∈ Finset.range (p - 1), ((2 * i).choose (i + (k + 1)) : ZMod p) / ((i + 1 : ℕ) : ZMod p) -
      2 * (-(-1 : ZMod p) ^ (k + 1) *
        ∑ i ∈ Finset.range (p - 1), ((2 * i).choose (i + k) : ZMod p) / ((i + 1 : ℕ) : ZMod p)) +
      (-1 : ZMod p) ^ (k + 1) *
        ∑ i ∈ Finset.range (p - 1), ((2 * i).choose (i + (k - 1)) : ZMod p) / ((i + 1 : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (k + 1) * ∑ i ∈ Finset.range (p - 1),
        (((2 * i).choose (i + (k + 1)) : ZMod p) + 2 * ((2 * i).choose (i + k) : ZMod p) +
          ((2 * i).choose (i + (k - 1)) : ZMod p)) / ((i + 1 : ℕ) : ZMod p) := by
    have hfac : ∀ a b c : ZMod p,
        (-1 : ZMod p) ^ (k + 1) * a - 2 * (-(-1 : ZMod p) ^ (k + 1) * b) +
          (-1 : ZMod p) ^ (k + 1) * c =
          (-1 : ZMod p) ^ (k + 1) * (a + 2 * b + c) := fun _ _ _ => by ring
    rw [hfac]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, gSeq]
  congr 1
  rw [sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (((2 * (i + 1)).choose ((i + 1) + k) : ℕ) : ZMod p) =
      ((2 * i).choose (i + (k + 1)) : ZMod p) + 2 * ((2 * i).choose (i + k) : ZMod p) +
        ((2 * i).choose (i + (k - 1)) : ZMod p) := by
    simpa [Nat.cast_add, Nat.cast_mul] using
      congr_arg (Nat.cast : ℕ → ZMod p) (choose_pascal_twice i k hk1)
  rw [hc]

private lemma fSeq_diff_eq (p k : ℕ) [Fact p.Prime] :
    fSeq p (k + 1) - fSeq p k = (∑ j ∈ Finset.Icc 1 k, gSeq p j) + (fSeq p 1 - fSeq p 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := fSeq_second_diff p (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    linear_combination ih + h2

private lemma fSeq_double_telescope (p k : ℕ) [Fact p.Prime] :
    fSeq p k =
      (∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ZMod p) * gSeq p j) +
        (k : ZMod p) * fSeq p 1 + (1 - (k : ZMod p)) * fSeq p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := fSeq_diff_eq p k
    rcases k with _ | k
    · have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
      simp only [hemp, Finset.sum_empty, zero_add]
      push_cast
      ring
    · have hk1 : 1 ≤ k + 1 := by omega
      have hsplit : ∑ j ∈ Finset.Icc 1 (k + 1), gSeq p j =
          (∑ j ∈ Finset.Icc 1 k, gSeq p j) + gSeq p (k + 1) :=
        Finset.sum_Icc_succ_top hk1 _
      have hcombine : (∑ j ∈ Finset.Icc 1 k, ((k + 1 - j : ℕ) : ZMod p) * gSeq p j) +
          ∑ j ∈ Finset.Icc 1 k, gSeq p j =
          ∑ j ∈ Finset.Icc 1 k, ((k + 2 - j : ℕ) : ZMod p) * gSeq p j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hnat : k + 1 - j + 1 = k + 2 - j := by omega
        have hcast : ((k + 1 - j : ℕ) : ZMod p) + 1 = ((k + 2 - j : ℕ) : ZMod p) := by
          simpa [Nat.cast_add, Nat.cast_one] using congr_arg (Nat.cast : ℕ → ZMod p) hnat
        rw [← hcast]
        ring
      have htop : ∑ j ∈ Finset.Icc 1 (k + 1), ((k + 2 - j : ℕ) : ZMod p) * gSeq p j =
          (∑ j ∈ Finset.Icc 1 k, ((k + 2 - j : ℕ) : ZMod p) * gSeq p j) + gSeq p (k + 1) := by
        rw [Finset.sum_Icc_succ_top hk1, show k + 2 - (k + 1) = 1 by omega, Nat.cast_one, one_mul]
      rw [Nat.add_sub_cancel] at ih ⊢
      rw [show k + 1 + 1 = k + 2 by omega] at htop ⊢
      have hk2 : ((k + 2 : ℕ) : ZMod p) = ((k + 1 : ℕ) : ZMod p) + 1 := by
        push_cast
        ring
      rw [hk2]
      linear_combination ih + hd + hsplit + hcombine - htop

private lemma catalan_pred_prime_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) :
    (catalan (p - 1) : ZMod p) = -1 := by
  have hc := succ_mul_catalan_eq_centralBinom (p - 1)
  rw [show p - 1 + 1 = p by omega, Nat.centralBinom_eq_two_mul_choose] at hc
  have h1 := Nat.add_one_mul_choose_eq (2 * (p - 1)) (p - 1)
  rw [show 2 * (p - 1) + 1 = 2 * p - 1 by omega, show p - 1 + 1 = p by omega] at h1
  have hsym : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
    rw [← Nat.choose_symm (by omega : p ≤ 2 * p - 1), show 2 * p - 1 - p = p - 1 by omega]
  rw [hsym, ← hc] at h1
  have hnat : (2 * p - 1) * catalan (p - 1) = (2 * p - 1).choose (p - 1) := by
    apply Nat.mul_left_cancel (by omega : 0 < p)
    linarith
  have hz : ((2 * p - 1 : ℕ) : ZMod p) * (catalan (p - 1) : ZMod p) =
      ((2 * p - 1).choose (p - 1) : ZMod p) := by
    simpa [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ZMod p) hnat
  have hlhs : ((2 * p - 1 : ℕ) : ZMod p) = -1 := by
    have hsum : ((2 * p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show 2 * p - 1 + 1 = 2 * p by omega,
        Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [Nat.cast_one] at hsum
    linear_combination hsum
  have hp_odd : p % 2 = 1 := by
    rcases prime_mod_six hp3 with h | h <;> omega
  have hrhs : ((2 * p - 1).choose (p - 1) : ZMod p) = 1 := by
    rw [choose_two_mul_sub_one_zmod p (p - 1) le_rfl, neg_one_pow_eq_ite]
    simp [show (p - 1) % 2 = 0 by omega]
  rw [hlhs, hrhs] at hz
  linear_combination -hz

private lemma fSeq_zero_and_one (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hcat : ∑ i ∈ Finset.range p, (catalan i : ZMod p) =
      (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 2)
    (hsq : ∑ i ∈ Finset.range (p - 1),
      (((2 * i).choose i : ZMod p) / (((i + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) :
    fSeq p 0 = (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2 ∧
      fSeq p 1 = -((3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2) +
        (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have hf0_cat : fSeq p 0 = ∑ i ∈ Finset.range (p - 1), (catalan i : ZMod p) := by
    rw [fSeq, pow_zero, one_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.add_zero]
    have hd0 : ((i + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hc : ((i + 1 : ℕ) : ZMod p) * (catalan i : ZMod p) = ((2 * i).choose i : ZMod p) := by
      simpa [Nat.cast_mul] using
        congr_arg (Nat.cast : ℕ → ZMod p)
          ((succ_mul_catalan_eq_centralBinom i).trans (Nat.centralBinom_eq_two_mul_choose i))
    rw [div_eq_iff hd0]
    linear_combination -hc
  have hcat_split : ∑ i ∈ Finset.range p, (catalan i : ZMod p) =
      (∑ i ∈ Finset.range (p - 1), (catalan i : ZMod p)) + (catalan (p - 1) : ZMod p) := by
    have hs := Finset.sum_range_succ (fun i => (catalan i : ZMod p)) (p - 1)
    rwa [show (p - 1) + 1 = p by omega] at hs
  have hf0 : fSeq p 0 = (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2 := by
    rw [hf0_cat]
    have hpred := catalan_pred_prime_zmod p hp3
    rw [hcat, hpred] at hcat_split
    have hsum : ∑ i ∈ Finset.range (p - 1), (catalan i : ZMod p) =
        (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 2 + 1 := by
      linear_combination -hcat_split
    rw [hsum]
    field_simp [h2]
    ring
  have hf1 : fSeq p 1 = -fSeq p 0 + (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) := by
    rw [fSeq, pow_one, neg_one_mul, ← hsq, hf0_cat, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hd0 : ((i + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hc1 : ((2 * i).choose (i + 1) : ZMod p) * ((i + 1 : ℕ) : ZMod p) =
        ((2 * i).choose i : ZMod p) * (i : ZMod p) := by
      have h := Nat.choose_succ_right_eq (2 * i) i
      rw [show 2 * i - i = i by omega] at h
      simpa [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ZMod p) h
    have hc2 : ((i + 1 : ℕ) : ZMod p) * (catalan i : ZMod p) = ((2 * i).choose i : ZMod p) := by
      simpa [Nat.cast_mul] using
        congr_arg (Nat.cast : ℕ → ZMod p)
          ((succ_mul_catalan_eq_centralBinom i).trans (Nat.centralBinom_eq_two_mul_choose i))
    have hi_cast : (i : ZMod p) = ((i + 1 : ℕ) : ZMod p) - 1 := by
      push_cast
      ring
    rw [hi_cast] at hc1
    field_simp [hd0]
    linear_combination -hc1 + ((i + 1 : ℕ) : ZMod p) * hc2
  exact ⟨hf0, by rw [hf1, hf0]⟩

lemma lemma_b16 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hcat : ∑ i ∈ Finset.range p, (catalan i : ZMod p) =
      (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 2)
    (hsq : ∑ i ∈ Finset.range (p - 1),
      (((2 * i).choose i : ZMod p) / (((i + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    (-1 : ZMod p) ^ k *
      ∑ i ∈ Finset.Icc 1 (p - 2), (((2 * i).choose (i + k) : ZMod p) / ((i + 1 : ℕ) : ZMod p)) =
      2 * (k : ZMod p) + (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 3) / 2 +
        (∑ i ∈ Finset.Icc 1 (k - 1), betaMod p i) -
        (k : ZMod p) * (∑ i ∈ Finset.Icc 1 (k - 1), (betaMod p i + 2) / (i : ZMod p)) := by
  rw [← fSeq_eq_Icc p k hp3 hk1, fSeq_double_telescope]
  obtain ⟨hf0, hf1⟩ := fSeq_zero_and_one p hp3 hcat hsq
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have hlin : (k : ZMod p) * fSeq p 1 + (1 - (k : ZMod p)) * fSeq p 0 =
      (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2 := by
    rw [hf0, hf1]
    field_simp [h2]
    ring
  have hg : ∀ j ∈ Finset.Icc 1 (k - 1),
      ((k - j : ℕ) : ZMod p) * gSeq p j =
        (betaMod p j + 2) - (k : ZMod p) * ((betaMod p j + 2) / (j : ZMod p)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj0 : (j : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hj.1 (by omega)
    have hb15 := pan_sun_b15 p hp3 j hj.1 (by omega)
    have hg_eq : gSeq p j = -(betaMod p j + 2) / (j : ZMod p) := by
      have hnum : (-1 : ZMod p) ^ (j + 1) * (alphaMod p j - 1) = -(betaMod p j + 2) := by
        rw [alphaMod, betaMod, pow_succ]
        have hsq1 : (-1 : ZMod p) ^ j * (-1 : ZMod p) ^ j = 1 := by
          rw [← mul_pow]
          simp
        calc
          (-1 : ZMod p) ^ j * (-1) * (2 * (-1) ^ j + (if 3 ∣ p - j then 3 else 0) - 1)
              = -2 * ((-1 : ZMod p) ^ j * (-1 : ZMod p) ^ j) -
                  (-1 : ZMod p) ^ j * ((if 3 ∣ p - j then 3 else 0) - 1) := by ring
          _ = -((-1 : ZMod p) ^ j * ((if 3 ∣ p - j then 3 else 0) - 1) + 2) := by
                rw [hsq1]
                ring
      rw [gSeq, hb15, mul_div_assoc', hnum]
    have hkj : ((k - j : ℕ) : ZMod p) = (k : ZMod p) - (j : ZMod p) := by
      rw [Nat.cast_sub (by omega)]
    rw [hg_eq, hkj]
    field_simp [hj0]
    ring
  have hsum_g : ∑ j ∈ Finset.Icc 1 (k - 1), ((k - j : ℕ) : ZMod p) * gSeq p j =
      (∑ j ∈ Finset.Icc 1 (k - 1), betaMod p j) + 2 * (k : ZMod p) - 2 -
        (k : ZMod p) * (∑ j ∈ Finset.Icc 1 (k - 1), (betaMod p j + 2) / (j : ZMod p)) := by
    rw [Finset.sum_congr rfl hg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_sub hk1, Nat.cast_one]
    ring
  rw [hsum_g, add_assoc _ ((k : ZMod p) * fSeq p 1), hlin]
  field_simp [h2]
  ring

/-! ## Lemma 3.1 (c-1) -/

private lemma triple_sum_to_c2 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hcat : ∑ i ∈ Finset.range p, (catalan i : ZMod p) =
      (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 2)
    (hsq : ∑ i ∈ Finset.range (p - 1),
      (((2 * i).choose i : ZMod p) / (((i + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) :
    ∑ k ∈ Finset.Icc 1 (p - 2), ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
      ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
        ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) =
      (∑ k ∈ Finset.Icc 1 (p - 2),
        (1 - alphaMod p k) * ∑ i ∈ Finset.Icc 1 (k - 1), (betaMod p i + 2) / (i : ZMod p)) +
      (∑ k ∈ Finset.Icc 1 (p - 2),
        ((alphaMod p k - 1) / (k : ZMod p)) * ∑ i ∈ Finset.Icc 1 (k - 1), betaMod p i) +
      2 * (∑ k ∈ Finset.Icc 1 (p - 2), (alphaMod p k - 1)) +
      ((3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 3) / 2) *
        (∑ k ∈ Finset.Icc 1 (p - 2), (alphaMod p k - 1) / (k : ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have hfactor : ∀ k ∈ Finset.Icc 1 (p - 2),
      ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
        ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) *
          ((2 * i).choose (i + k) : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) =
        ((-1 : ZMod p) ^ k *
          ∑ j ∈ Finset.Icc 1 (p - 2), (((2 * j).choose (j + k) : ZMod p) / ((j + 1 : ℕ) : ZMod p))) *
          (∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p))) := by
    intro k _
    calc
      ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
          ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) *
            ((2 * i).choose (i + k) : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) =
          ∑ j ∈ Finset.Icc 1 (p - 2),
            (((-1 : ZMod p) ^ k * (((2 * j).choose (j + k) : ZMod p) / ((j + 1 : ℕ) : ZMod p))) *
              ∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ((-1 : ZMod p) ^ k *
            ∑ j ∈ Finset.Icc 1 (p - 2), (((2 * j).choose (j + k) : ZMod p) / ((j + 1 : ℕ) : ZMod p))) *
            (∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hfactor]
  have hplug : ∀ k ∈ Finset.Icc 1 (p - 2),
      ((-1 : ZMod p) ^ k *
        ∑ j ∈ Finset.Icc 1 (p - 2), (((2 * j).choose (j + k) : ZMod p) / ((j + 1 : ℕ) : ZMod p))) *
        (∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose (i + k) : ZMod p) / (i : ZMod p))) =
      (1 - alphaMod p k) * (∑ i ∈ Finset.Icc 1 (k - 1), (betaMod p i + 2) / (i : ZMod p)) +
        ((alphaMod p k - 1) / (k : ZMod p)) * (∑ i ∈ Finset.Icc 1 (k - 1), betaMod p i) +
        2 * (alphaMod p k - 1) +
        ((3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 3) / 2) * ((alphaMod p k - 1) / (k : ZMod p)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (k : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt hk.1 (by omega)
    rw [lemma_b16 p hp3 hcat hsq k hk.1 hk.2, pan_sun_b15 p hp3 k hk.1 (by omega)]
    field_simp [hk0, h2]
    ring
  rw [Finset.sum_congr rfl hplug]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private def alphaInt (c k : ℕ) : ℤ :=
  2 * (-1 : ℤ) ^ k + (if k % 3 = c then 3 else 0) - 1

private def betaInt (c i : ℕ) : ℤ :=
  (-1 : ℤ) ^ i * ((if i % 3 = c then 3 else 0) - 1)

private def omegaVal1 (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => -2
  | 4 => 2
  | _ => -1

private def BVal1 (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 0
  | 1 => -2
  | 2 => -3
  | 3 => -2
  | 4 => 0
  | _ => 1

private def omegaVal5 (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 0
  | 1 => -3
  | 2 => 1
  | 3 => -2
  | 4 => -1
  | _ => -1

private def BVal5 (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | _ => 1

private def W1 (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 2
  | 1 => 0
  | 2 => 0
  | 3 => 6
  | 4 => 4
  | _ => 0

private def W5 (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 0
  | 1 => 6
  | 2 => 4
  | 3 => 0
  | 4 => 2
  | _ => 0

private lemma sum_alphaInt1 (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, alphaInt 1 r = omegaVal1 k := by
  induction k with
  | zero => simp [omegaVal1]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases hm with h | h | h | h | h | h <;>
    · have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      have h3 : (k + 1) % 3 = (k % 6 + 1) % 3 := by omega
      have h2 : (-1 : ℤ) ^ (k + 1) = if (k + 1) % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite _
      have h2m : (k + 1) % 2 = (k % 6 + 1) % 2 := by omega
      simp [omegaVal1, alphaInt, h, h1, h3, h2, h2m]

private lemma sum_betaInt1 (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, betaInt 1 r = BVal1 k := by
  induction k with
  | zero => simp [BVal1]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases hm with h | h | h | h | h | h <;>
    · have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      have h3 : (k + 1) % 3 = (k % 6 + 1) % 3 := by omega
      have h2 : (-1 : ℤ) ^ (k + 1) = if (k + 1) % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite _
      have h2m : (k + 1) % 2 = (k % 6 + 1) % 2 := by omega
      simp [BVal1, betaInt, h, h1, h3, h2, h2m]

private lemma sum_alphaInt5 (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, alphaInt 2 r = omegaVal5 k := by
  induction k with
  | zero => simp [omegaVal5]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases hm with h | h | h | h | h | h <;>
    · have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      have h3 : (k + 1) % 3 = (k % 6 + 1) % 3 := by omega
      have h2 : (-1 : ℤ) ^ (k + 1) = if (k + 1) % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite _
      have h2m : (k + 1) % 2 = (k % 6 + 1) % 2 := by omega
      simp [omegaVal5, alphaInt, h, h1, h3, h2, h2m]

private lemma sum_betaInt5 (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, betaInt 2 r = BVal5 k := by
  induction k with
  | zero => simp [BVal5]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hm : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases hm with h | h | h | h | h | h <;>
    · have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      have h3 : (k + 1) % 3 = (k % 6 + 1) % 3 := by omega
      have h2 : (-1 : ℤ) ^ (k + 1) = if (k + 1) % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite _
      have h2m : (k + 1) % 2 = (k % 6 + 1) % 2 := by omega
      simp [BVal5, betaInt, h, h1, h3, h2, h2m]

private lemma W1_identity (m : ℕ) (hm1 : 1 ≤ m) :
    alphaInt 1 m * BVal1 (m - 1) + (betaInt 1 m + 2) * (omegaVal1 m - (-1)) = W1 m := by
  have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
  · have hp : (m - 1) % 6 = (m % 6 + 5) % 6 := by omega
    have h3 : m % 3 = (m % 6) % 3 := by omega
    have h2 : (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite _
    have h2m : m % 2 = (m % 6) % 2 := by omega
    simp [alphaInt, betaInt, BVal1, omegaVal1, W1, h, hp, h3, h2, h2m]

private lemma W5_identity (m : ℕ) (hm1 : 1 ≤ m) :
    alphaInt 2 m * BVal5 (m - 1) + (betaInt 2 m + 2) * (omegaVal5 m - (-2)) + (-3) * alphaInt 2 m =
      W5 m := by
  have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;>
  · have hp : (m - 1) % 6 = (m % 6 + 5) % 6 := by omega
    have h3 : m % 3 = (m % 6) % 3 := by omega
    have h2 : (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := neg_one_pow_eq_ite _
    have h2m : m % 2 = (m % 6) % 2 := by omega
    simp [alphaInt, betaInt, BVal5, omegaVal5, W5, h, hp, h3, h2, h2m]

private lemma W1_mod_six (m : ℕ) : W1 (m % 6) = W1 m := by
  simp [W1]

private lemma W5_mod_six (m : ℕ) : W5 (m % 6) = W5 m := by
  simp [W5]

private lemma sum_Icc_mod_six (p : ℕ) [Fact p.Prime] (W : ℕ → ZMod p) :
    ∑ m ∈ Finset.Icc 1 (p - 1), W (m % 6) / (m : ZMod p) =
      ∑ r ∈ Finset.range 6, W r * Rmod p r := by
  have hmaps : ∀ m ∈ Finset.Icc 1 (p - 1), m % 6 ∈ Finset.range 6 := fun m _ =>
    Finset.mem_range.mpr (Nat.mod_lt m (by omega))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => W (m % 6) / (m : ZMod p))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Rmod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_filter] at hm
  rw [hm.2, div_eq_mul_inv]

private lemma sum_Icc_pred_two_mod_six (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (W : ℕ → ZMod p) :
    ∑ m ∈ Finset.Icc 1 (p - 2), W (m % 6) / (m : ZMod p) =
      (∑ r ∈ Finset.range 6, W r * Rmod p r) + W ((p - 1) % 6) := by
  have hsplit : ∑ m ∈ Finset.Icc 1 (p - 1), W (m % 6) / (m : ZMod p) =
      (∑ m ∈ Finset.Icc 1 (p - 2), W (m % 6) / (m : ZMod p)) +
        W ((p - 1) % 6) / ((p - 1 : ℕ) : ZMod p) := by
    have hs := Finset.sum_Icc_succ_top (by omega : 1 ≤ (p - 2) + 1)
      (fun m => W (m % 6) / (m : ZMod p))
    rwa [show (p - 2) + 1 = p - 1 by omega] at hs
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hsum : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show p - 1 + 1 = p by omega, ZMod.natCast_self]
    rw [Nat.cast_one] at hsum
    linear_combination hsum
  rw [sum_Icc_mod_six p W, hpm1, div_neg, div_one] at hsplit
  linear_combination -hsplit

private lemma alphaMod_sub_one_cast {p k : ℕ} (hkp : k ≤ p) :
    alphaMod p k - 1 = (alphaInt (p % 3) k : ZMod p) := by
  simp only [alphaMod, alphaInt, three_dvd_sub_iff hkp]
  push_cast
  ring

private lemma betaMod_cast {p i : ℕ} (hip : i ≤ p) :
    betaMod p i = (betaInt (p % 3) i : ZMod p) := by
  simp only [betaMod, betaInt, three_dvd_sub_iff hip]
  push_cast
  ring

lemma triple_sum_c1 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hchi : (jacobiSym (p : ℤ) 3 : ZMod p) = if p % 6 = 1 then 1 else -1)
    (hcat : ∑ i ∈ Finset.range p, (catalan i : ZMod p) =
      (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 2)
    (hsq : ∑ i ∈ Finset.range (p - 1),
      (((2 * i).choose i : ZMod p) / (((i + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1)
    (hR1 : p % 6 = 1 →
      Rmod p 0 = -(qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
      Rmod p 1 = (qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 ∧
      Rmod p 2 = -(qp p 2 : ZMod p) / 3 ∧
      Rmod p 3 = (qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
      Rmod p 4 = -(qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 ∧
      Rmod p 5 = (qp p 2 : ZMod p) / 3)
    (hR5 : p % 6 = 5 →
      Rmod p 0 = -(qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
      Rmod p 1 = (qp p 2 : ZMod p) / 3 ∧
      Rmod p 2 = -(qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4 ∧
      Rmod p 3 = (qp p 2 : ZMod p) / 3 - (qp p 3 : ZMod p) / 4 ∧
      Rmod p 4 = -(qp p 2 : ZMod p) / 3 ∧
      Rmod p 5 = (qp p 2 : ZMod p) / 3 + (qp p 3 : ZMod p) / 4) :
    ∑ k ∈ Finset.Icc 1 (p - 2), ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
      ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
        ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) =
      (jacobiSym (p : ℤ) 3 : ZMod p) * (1 - (qp p 3 : ZMod p)) - 1 := by
  have hp5 := prime_ge_five hp3
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_pos_lt (p := p) (n := 3) (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_pos_lt (p := p) (n := 4) (by omega) (by omega)
  rw [triple_sum_to_c2 p hp3 hcat hsq]
  rw [sum_Icc_mul_sum_Icc (p - 2) (fun k => 1 - alphaMod p k)
    (fun i => (betaMod p i + 2) / (i : ZMod p))]
  rcases prime_mod_six hp3 with hp6 | hp6
  · have hp3m : p % 3 = 1 := by omega
    have hchi1 : (jacobiSym (p : ℤ) 3 : ZMod p) = 1 := by simp [hchi, hp6]
    have hcoeffB : (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 3) / 2 = 0 := by
      rw [hchi1]
      field_simp [h2]
      ring
    have homega_sum : ∀ k ≤ p - 2,
        ∑ r ∈ Finset.Icc 1 k, (alphaMod p r - 1) = (omegaVal1 k : ZMod p) := by
      intro k hk
      have hcongr : ∑ r ∈ Finset.Icc 1 k, (alphaMod p r - 1) =
          ∑ r ∈ Finset.Icc 1 k, (alphaInt 1 r : ZMod p) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [alphaMod_sub_one_cast (by omega), hp3m]
      rw [hcongr, ← Int.cast_sum, sum_alphaInt1]
    have hB_sum : ∀ k ≤ p - 2,
        ∑ r ∈ Finset.Icc 1 k, betaMod p r = (BVal1 k : ZMod p) := by
      intro k hk
      have hcongr : ∑ r ∈ Finset.Icc 1 k, betaMod p r =
          ∑ r ∈ Finset.Icc 1 k, (betaInt 1 r : ZMod p) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [betaMod_cast (by omega), hp3m]
      rw [hcongr, ← Int.cast_sum, sum_betaInt1]
    have hTD_help : ∀ m ∈ Finset.Icc 1 (p - 2),
        (∑ k ∈ Finset.Icc 1 (p - 2), (1 - alphaMod p k)) -
          ∑ k ∈ Finset.Icc 1 m, (1 - alphaMod p k) =
          (omegaVal1 m : ZMod p) - (-1 : ZMod p) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hneg : ∀ n ≤ p - 2,
          ∑ k ∈ Finset.Icc 1 n, (1 - alphaMod p k) = -(omegaVal1 n : ZMod p) := by
        intro n hn
        have h : ∑ k ∈ Finset.Icc 1 n, (1 - alphaMod p k) =
            - ∑ k ∈ Finset.Icc 1 n, (alphaMod p k - 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h, homega_sum n hn]
      rw [hneg (p - 2) le_rfl, hneg m hm.2]
      have hp2m : (p - 2) % 6 = 5 := by omega
      have hwtop : omegaVal1 (p - 2) = -1 := by simp [omegaVal1, hp2m]
      rw [hwtop]
      push_cast
      ring
    have hcomb : (∑ m ∈ Finset.Icc 1 (p - 2),
          ((betaMod p m + 2) / (m : ZMod p)) *
            ((∑ k ∈ Finset.Icc 1 (p - 2), (1 - alphaMod p k)) -
              ∑ k ∈ Finset.Icc 1 m, (1 - alphaMod p k))) +
        (∑ m ∈ Finset.Icc 1 (p - 2),
          ((alphaMod p m - 1) / (m : ZMod p)) * ∑ i ∈ Finset.Icc 1 (m - 1), betaMod p i) =
        ∑ m ∈ Finset.Icc 1 (p - 2), (W1 (m % 6) : ZMod p) / (m : ZMod p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hTD_help m hm]
      rw [Finset.mem_Icc] at hm
      rw [hB_sum (m - 1) (by omega), alphaMod_sub_one_cast (by omega),
        betaMod_cast (by omega), hp3m, W1_mod_six, ← W1_identity m hm.1]
      push_cast
      ring
    rw [hcoeffB, zero_mul, add_zero, hcomb, homega_sum (p - 2) le_rfl]
    have hp2m : (p - 2) % 6 = 5 := by omega
    have hwtop : omegaVal1 (p - 2) = -1 := by simp [omegaVal1, hp2m]
    rw [hwtop, sum_Icc_pred_two_mod_six p hp3 (fun r => (W1 r : ZMod p))]
    have hpm1 : (p - 1) % 6 = 0 := by omega
    rw [hpm1]
    have hR := hR1 hp6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hWvals : W1 0 = 2 ∧ W1 1 = 0 ∧ W1 2 = 0 ∧ W1 3 = 6 ∧ W1 4 = 4 ∧ W1 5 = 0 := by
      simp [W1]
    rcases hWvals with ⟨w0, w1, w2, w3v, w4, w5⟩
    rw [w0, w1, w2, w3v, w4, w5, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hchi1]
    push_cast
    field_simp [h3, h4]
    ring
  · have hp3m : p % 3 = 2 := by omega
    have hchi5 : (jacobiSym (p : ℤ) 3 : ZMod p) = -1 := by simp [hchi, hp6]
    have hcoeffB : (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 3) / 2 = (-3 : ZMod p) := by
      rw [hchi5]
      field_simp [h2]
      ring
    have homega_sum : ∀ k ≤ p - 2,
        ∑ r ∈ Finset.Icc 1 k, (alphaMod p r - 1) = (omegaVal5 k : ZMod p) := by
      intro k hk
      have hcongr : ∑ r ∈ Finset.Icc 1 k, (alphaMod p r - 1) =
          ∑ r ∈ Finset.Icc 1 k, (alphaInt 2 r : ZMod p) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [alphaMod_sub_one_cast (by omega), hp3m]
      rw [hcongr, ← Int.cast_sum, sum_alphaInt5]
    have hB_sum : ∀ k ≤ p - 2,
        ∑ r ∈ Finset.Icc 1 k, betaMod p r = (BVal5 k : ZMod p) := by
      intro k hk
      have hcongr : ∑ r ∈ Finset.Icc 1 k, betaMod p r =
          ∑ r ∈ Finset.Icc 1 k, (betaInt 2 r : ZMod p) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [betaMod_cast (by omega), hp3m]
      rw [hcongr, ← Int.cast_sum, sum_betaInt5]
    have hTD_help : ∀ m ∈ Finset.Icc 1 (p - 2),
        (∑ k ∈ Finset.Icc 1 (p - 2), (1 - alphaMod p k)) -
          ∑ k ∈ Finset.Icc 1 m, (1 - alphaMod p k) =
          (omegaVal5 m : ZMod p) - (-2 : ZMod p) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hneg : ∀ n ≤ p - 2,
          ∑ k ∈ Finset.Icc 1 n, (1 - alphaMod p k) = -(omegaVal5 n : ZMod p) := by
        intro n hn
        have h : ∑ k ∈ Finset.Icc 1 n, (1 - alphaMod p k) =
            - ∑ k ∈ Finset.Icc 1 n, (alphaMod p k - 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h, homega_sum n hn]
      rw [hneg (p - 2) le_rfl, hneg m hm.2]
      have hp2m : (p - 2) % 6 = 3 := by omega
      have hwtop : omegaVal5 (p - 2) = -2 := by simp [omegaVal5, hp2m]
      rw [hwtop]
      push_cast
      ring
    have hcomb : (∑ m ∈ Finset.Icc 1 (p - 2),
          ((betaMod p m + 2) / (m : ZMod p)) *
            ((∑ k ∈ Finset.Icc 1 (p - 2), (1 - alphaMod p k)) -
              ∑ k ∈ Finset.Icc 1 m, (1 - alphaMod p k))) +
        (∑ m ∈ Finset.Icc 1 (p - 2),
          ((alphaMod p m - 1) / (m : ZMod p)) * ∑ i ∈ Finset.Icc 1 (m - 1), betaMod p i) +
        (-3 : ZMod p) * (∑ m ∈ Finset.Icc 1 (p - 2), (alphaMod p m - 1) / (m : ZMod p)) =
        ∑ m ∈ Finset.Icc 1 (p - 2), (W5 (m % 6) : ZMod p) / (m : ZMod p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hTD_help m hm]
      rw [Finset.mem_Icc] at hm
      rw [hB_sum (m - 1) (by omega), alphaMod_sub_one_cast (by omega),
        betaMod_cast (by omega), hp3m, W5_mod_six, ← W5_identity m hm.1]
      push_cast
      ring
    rw [hcoeffB]
    have hrearr : (∑ i ∈ Finset.Icc 1 (p - 2),
          (betaMod p i + 2) / (i : ZMod p) *
            ((∑ k ∈ Finset.Icc 1 (p - 2), (1 - alphaMod p k)) -
              ∑ k ∈ Finset.Icc 1 i, (1 - alphaMod p k))) +
        (∑ k ∈ Finset.Icc 1 (p - 2),
          (alphaMod p k - 1) / (k : ZMod p) * ∑ i ∈ Finset.Icc 1 (k - 1), betaMod p i) +
        2 * ∑ k ∈ Finset.Icc 1 (p - 2), (alphaMod p k - 1) +
        (-3) * ∑ k ∈ Finset.Icc 1 (p - 2), (alphaMod p k - 1) / (k : ZMod p) =
      ((∑ m ∈ Finset.Icc 1 (p - 2),
          ((betaMod p m + 2) / (m : ZMod p)) *
            ((∑ k ∈ Finset.Icc 1 (p - 2), (1 - alphaMod p k)) -
              ∑ k ∈ Finset.Icc 1 m, (1 - alphaMod p k))) +
        (∑ m ∈ Finset.Icc 1 (p - 2),
          ((alphaMod p m - 1) / (m : ZMod p)) * ∑ i ∈ Finset.Icc 1 (m - 1), betaMod p i) +
        (-3 : ZMod p) * (∑ m ∈ Finset.Icc 1 (p - 2), (alphaMod p m - 1) / (m : ZMod p))) +
        2 * ∑ k ∈ Finset.Icc 1 (p - 2), (alphaMod p k - 1) := by ring
    rw [hrearr, hcomb, homega_sum (p - 2) le_rfl]
    have hp2m : (p - 2) % 6 = 3 := by omega
    have hwtop : omegaVal5 (p - 2) = -2 := by simp [omegaVal5, hp2m]
    rw [hwtop, sum_Icc_pred_two_mod_six p hp3 (fun r => (W5 r : ZMod p))]
    have hpm1 : (p - 1) % 6 = 4 := by omega
    rw [hpm1]
    have hR := hR5 hp6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hWvals : W5 0 = 0 ∧ W5 1 = 6 ∧ W5 2 = 4 ∧ W5 3 = 0 ∧ W5 4 = 2 ∧ W5 5 = 0 := by
      simp [W5]
    rcases hWvals with ⟨w0, w1, w2, w3v, w4, w5⟩
    rw [w0, w1, w2, w3v, w4, w5, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2,
      hchi5]
    push_cast
    field_simp [h3, h4]
    ring

end Mod3Triple

namespace Mod4Sec4

open Finset BigOperators OMA.S_oeis_a295132

def qp (p a : ℕ) : ℤ := ((a : ℤ) ^ (p - 1) - 1) / (p : ℤ)

def Hq (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)

def Hmod (p n : ℕ) : ZMod p := ∑ k ∈ Finset.Icc 1 n, (k : ZMod p)⁻¹

def S (i j : ℕ) : ℤ :=
  ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) +
  2 * ∑ k ∈ Finset.Icc 1 (min i j),
    (-1 : ℤ) ^ k * ((2 * i).choose (i + k) : ℤ) * ((2 * j).choose (j + k) : ℤ)

-- p-local rational congruence micro-library

def PInt (p : ℕ) (q : ℚ) : Prop :=
  ∃ u : ℤ, ∃ d : ℕ, ¬ p ∣ d ∧ q = (u : ℚ) / (d : ℚ)

def QEqMod (p k : ℕ) (a b : ℚ) : Prop :=
  ∃ u : ℤ, ∃ d : ℕ, ¬ p ∣ d ∧ a - b = ((u * (p : ℤ) ^ k : ℤ) : ℚ) / (d : ℚ)

def PIntVal (p : ℕ) [Fact p.Prime] (q : ℚ) (z : ZMod p) : Prop :=
  ∃ u : ℤ, ∃ d : ℕ, ¬ p ∣ d ∧ q = (u : ℚ) / (d : ℚ) ∧ (u : ZMod p) / (d : ZMod p) = z

lemma p_not_dvd_ne_zero {p d : ℕ} (hd : ¬ p ∣ d) : (d : ℚ) ≠ 0 := by
  intro h
  have hd0 : d = 0 := by exact_mod_cast h
  exact hd (hd0 ▸ dvd_zero p)

lemma p_not_dvd_zmod_ne_zero {p d : ℕ} [Fact p.Prime] (hd : ¬ p ∣ d) : (d : ZMod p) ≠ 0 := by
  intro h
  exact hd ((ZMod.natCast_eq_zero_iff d p).mp h)

lemma not_dvd_of_lt {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) : ¬ p ∣ k := fun h => by
  have := Nat.le_of_dvd (by omega) h
  omega

lemma PInt.int {p : ℕ} (hp : p.Prime) (u : ℤ) : PInt p (u : ℚ) :=
  ⟨u, 1, hp.not_dvd_one, by simp⟩

lemma PInt.nat {p : ℕ} (hp : p.Prime) (n : ℕ) : PInt p (n : ℚ) := by
  simpa using PInt.int hp (n : ℤ)

lemma PInt.div_nat {p : ℕ} (u : ℤ) {d : ℕ} (hd : ¬ p ∣ d) :
    PInt p ((u : ℚ) / (d : ℚ)) :=
  ⟨u, d, hd, rfl⟩

lemma PInt.neg {p : ℕ} {a : ℚ} (ha : PInt p a) : PInt p (-a) := by
  rcases ha with ⟨u, d, hd, rfl⟩
  exact ⟨-u, d, hd, by push_cast; ring⟩

lemma PInt.add {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : PInt p a) (hb : PInt p b) :
    PInt p (a + b) := by
  rcases ha with ⟨u₁, d₁, hd₁, rfl⟩
  rcases hb with ⟨u₂, d₂, hd₂, rfl⟩
  refine ⟨u₁ * d₂ + u₂ * d₁, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_⟩
  have h1 : (d₁ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₁
  have h2 : (d₂ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₂
  push_cast
  field_simp

lemma PInt.sub {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : PInt p a) (hb : PInt p b) :
    PInt p (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hp hb.neg

lemma PInt.mul {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : PInt p a) (hb : PInt p b) :
    PInt p (a * b) := by
  rcases ha with ⟨u₁, d₁, hd₁, rfl⟩
  rcases hb with ⟨u₂, d₂, hd₂, rfl⟩
  refine ⟨u₁ * u₂, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_⟩
  push_cast
  ring

lemma PInt.div_nat_right {p : ℕ} (hp : p.Prime) {a : ℚ} (ha : PInt p a) {d : ℕ} (hd : ¬ p ∣ d) :
    PInt p (a / (d : ℚ)) := by
  rcases ha with ⟨u, d₁, hd₁, rfl⟩
  refine ⟨u, d₁ * d, hp.not_dvd_mul hd₁ hd, ?_⟩
  push_cast
  ring

lemma PInt.sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ x ∈ s, PInt p (f x)) : PInt p (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PInt.int hp 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma PInt_Hq {p n : ℕ} (hp : p.Prime) (hn : n < p) : PInt p (Hq n) := by
  apply PInt.sum hp
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact ⟨1, k, not_dvd_of_lt hk.1 (by omega), by simp⟩

lemma QEqMod.refl {p k : ℕ} (hp : p.Prime) (a : ℚ) : QEqMod p k a a :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

lemma QEqMod.of_eq {p k : ℕ} (hp : p.Prime) {a b : ℚ} (h : a = b) : QEqMod p k a b := by
  subst h
  exact QEqMod.refl hp a

lemma QEqMod.symm {p k : ℕ} {a b : ℚ} (h : QEqMod p k a b) : QEqMod p k b a := by
  rcases h with ⟨u, d, hd, heq⟩
  refine ⟨-u, d, hd, ?_⟩
  have h1 : b - a = -(a - b) := by ring
  rw [h1, heq]
  push_cast
  ring

lemma QEqMod.trans {p k : ℕ} (hp : p.Prime) {a b c : ℚ}
    (h1 : QEqMod p k a b) (h2 : QEqMod p k b c) : QEqMod p k a c := by
  rcases h1 with ⟨u₁, d₁, hd₁, he1⟩
  rcases h2 with ⟨u₂, d₂, hd₂, he2⟩
  refine ⟨u₁ * d₂ + u₂ * d₁, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_⟩
  have hne1 : (d₁ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₁
  have hne2 : (d₂ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₂
  have hsub : a - c = (a - b) + (b - c) := by ring
  rw [hsub, he1, he2]
  push_cast
  field_simp

lemma QEqMod.add {p k : ℕ} (hp : p.Prime) {a₁ b₁ a₂ b₂ : ℚ}
    (h1 : QEqMod p k a₁ b₁) (h2 : QEqMod p k a₂ b₂) : QEqMod p k (a₁ + a₂) (b₁ + b₂) := by
  rcases h1 with ⟨u₁, d₁, hd₁, he1⟩
  rcases h2 with ⟨u₂, d₂, hd₂, he2⟩
  refine ⟨u₁ * d₂ + u₂ * d₁, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_⟩
  have hne1 : (d₁ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₁
  have hne2 : (d₂ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₂
  have hsub : a₁ + a₂ - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
  rw [hsub, he1, he2]
  push_cast
  field_simp

lemma QEqMod.neg {p k : ℕ} {a b : ℚ} (h : QEqMod p k a b) : QEqMod p k (-a) (-b) := by
  rcases h with ⟨u, d, hd, he⟩
  refine ⟨-u, d, hd, ?_⟩
  have hsub : -a - (-b) = -(a - b) := by ring
  rw [hsub, he]
  push_cast
  ring

lemma QEqMod.sub {p k : ℕ} (hp : p.Prime) {a₁ b₁ a₂ b₂ : ℚ}
    (h1 : QEqMod p k a₁ b₁) (h2 : QEqMod p k a₂ b₂) : QEqMod p k (a₁ - a₂) (b₁ - b₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h1.add hp h2.neg

lemma QEqMod.mul_left {p k : ℕ} (hp : p.Prime) {c a b : ℚ}
    (hc : PInt p c) (h : QEqMod p k a b) : QEqMod p k (c * a) (c * b) := by
  rcases hc with ⟨uc, dc, hdc, rfl⟩
  rcases h with ⟨u, d, hd, he⟩
  refine ⟨uc * u, dc * d, hp.not_dvd_mul hdc hd, ?_⟩
  have hsub : (uc : ℚ) / (dc : ℚ) * a - (uc : ℚ) / (dc : ℚ) * b =
      (uc : ℚ) / (dc : ℚ) * (a - b) := by ring
  rw [hsub, he]
  push_cast
  ring

lemma QEqMod.mul_right {p k : ℕ} (hp : p.Prime) {c a b : ℚ}
    (hc : PInt p c) (h : QEqMod p k a b) : QEqMod p k (a * c) (b * c) := by
  rw [mul_comm a c, mul_comm b c]
  exact h.mul_left hp hc

lemma QEqMod.mul {p k : ℕ} (hp : p.Prime) {a₁ b₁ a₂ b₂ : ℚ}
    (ha₁ : PInt p a₁) (hb₂ : PInt p b₂)
    (h1 : QEqMod p k a₁ b₁) (h2 : QEqMod p k a₂ b₂) : QEqMod p k (a₁ * a₂) (b₁ * b₂) :=
  (h2.mul_left hp ha₁).trans hp (h1.mul_right hp hb₂)

lemma QEqMod.div_nat {p k : ℕ} (hp : p.Prime) {a b : ℚ} {d : ℕ} (hd : ¬ p ∣ d)
    (h : QEqMod p k a b) : QEqMod p k (a / (d : ℚ)) (b / (d : ℚ)) := by
  have h1 : PInt p ((1 : ℤ) / (d : ℚ)) := PInt.div_nat 1 hd
  simpa [div_eq_mul_inv, mul_comm] using h.mul_left hp h1

lemma QEqMod.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ x ∈ s, QEqMod p k (f x) (g x)) : QEqMod p k (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QEqMod.refl hp 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma QEqMod.mul_p {p : ℕ} {a b : ℚ} (h : QEqMod p 1 a b) :
    QEqMod p 2 ((p : ℚ) * a) ((p : ℚ) * b) := by
  rcases h with ⟨u, d, hd, he⟩
  refine ⟨u, d, hd, ?_⟩
  have hsub : (p : ℚ) * a - (p : ℚ) * b = (p : ℚ) * (a - b) := by ring
  rw [hsub, he]
  push_cast
  ring

lemma QEqMod.weaken_2_to_1 {p : ℕ} {a b : ℚ} (h : QEqMod p 2 a b) : QEqMod p 1 a b := by
  rcases h with ⟨u, d, hd, he⟩
  refine ⟨u * p, d, hd, ?_⟩
  rw [he]
  push_cast
  ring

lemma QEqMod.of_int_modEq {p k : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ) ^ k]) : QEqMod p k (a : ℚ) (b : ℚ) := by
  have hdvd : ((p : ℤ) ^ k) ∣ (a - b) := h.symm.dvd
  rcases hdvd with ⟨u, hu⟩
  refine ⟨u, 1, hp.not_dvd_one, ?_⟩
  have : (a : ℚ) - (b : ℚ) = ((a - b : ℤ) : ℚ) := by push_cast; ring
  rw [this, hu]
  push_cast
  ring

lemma QEqMod.to_int_modEq {p k : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : QEqMod p k (a : ℚ) (b : ℚ)) : a ≡ b [ZMOD (p : ℤ) ^ k] := by
  rcases h with ⟨u, d, hd, he⟩
  have hne : (d : ℚ) ≠ 0 := p_not_dvd_ne_zero hd
  have hq : ((a - b : ℤ) : ℚ) * (d : ℚ) = ((u * (p : ℤ) ^ k : ℤ) : ℚ) := by
    have : (a : ℚ) - (b : ℚ) = ((a - b : ℤ) : ℚ) := by push_cast; ring
    rw [← this, he]
    field_simp
  have hz : (a - b) * (d : ℤ) = u * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : (p : ℤ) ^ k ∣ (a - b) * (d : ℤ) := ⟨u, by linarith⟩
  have hcop_nat : Nat.Coprime (p ^ k) d := (hp.coprime_iff_not_dvd.mpr hd).pow_left k
  have hcop : IsCoprime ((p : ℤ) ^ k) (d : ℤ) := by
    exact_mod_cast hcop_nat.isCoprime
  have hdvd2 : (p : ℤ) ^ k ∣ (a - b) := hcop.dvd_of_dvd_mul_right hdvd
  exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd2)

lemma QEqMod.of_mul_p_sq {p : ℕ} {a b c : ℚ}
    (hc : PInt p c) (h : a - b = (p : ℚ) ^ 2 * c) : QEqMod p 2 a b := by
  rcases hc with ⟨u, d, hd, rfl⟩
  refine ⟨u, d, hd, ?_⟩
  rw [h]
  push_cast
  ring

lemma qeq2_inv_of_one_add_mul_p {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d)
    {c : ℚ} (hc : PInt p c) (h : QEqMod p 2 (d : ℚ) (1 + (p : ℚ) * c)) :
    QEqMod p 2 (1 / (d : ℚ)) (1 - (p : ℚ) * c) := by
  have hne : (d : ℚ) ≠ 0 := p_not_dvd_ne_zero hd
  have h1mc : PInt p (1 - (p : ℚ) * c) :=
    (PInt.int hp 1).sub hp ((PInt.nat hp p).mul hp hc)
  have hmul : QEqMod p 2 ((d : ℚ) * (1 - (p : ℚ) * c)) ((1 + (p : ℚ) * c) * (1 - (p : ℚ) * c)) :=
    h.mul_right hp h1mc
  have hsq : QEqMod p 2 ((1 + (p : ℚ) * c) * (1 - (p : ℚ) * c)) 1 := by
    apply QEqMod.of_mul_p_sq (hc.mul hp hc).neg
    ring
  have h1 : QEqMod p 2 (1 - (d : ℚ) * (1 - (p : ℚ) * c)) 0 := by
    have h0 := hmul.trans hp hsq
    simpa using (QEqMod.refl hp 1).sub hp h0
  have hdiv := h1.div_nat hp hd
  have heq : (1 - (d : ℚ) * (1 - (p : ℚ) * c)) / (d : ℚ) = 1 / (d : ℚ) - (1 - (p : ℚ) * c) := by
    field_simp
  rw [heq] at hdiv
  rcases hdiv with ⟨u, d', hd', he⟩
  exact ⟨u, d', hd', by simpa using he⟩

lemma qeq2_inv_of_neg_one_add_mul_p {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d)
    {c : ℚ} (hc : PInt p c) (h : QEqMod p 2 (d : ℚ) (-1 + (p : ℚ) * c)) :
    QEqMod p 2 (1 / (d : ℚ)) (-1 - (p : ℚ) * c) := by
  have hne : (d : ℚ) ≠ 0 := p_not_dvd_ne_zero hd
  have hm : PInt p (-1 - (p : ℚ) * c) :=
    (PInt.int hp (-1)).sub hp ((PInt.nat hp p).mul hp hc)
  have hmul : QEqMod p 2 ((d : ℚ) * (-1 - (p : ℚ) * c)) ((-1 + (p : ℚ) * c) * (-1 - (p : ℚ) * c)) :=
    h.mul_right hp hm
  have hsq : QEqMod p 2 ((-1 + (p : ℚ) * c) * (-1 - (p : ℚ) * c)) 1 := by
    apply QEqMod.of_mul_p_sq (hc.mul hp hc).neg
    ring
  have h1 : QEqMod p 2 (1 - (d : ℚ) * (-1 - (p : ℚ) * c)) 0 := by
    have h0 := hmul.trans hp hsq
    simpa using (QEqMod.refl hp 1).sub hp h0
  have hdiv := h1.div_nat hp hd
  have heq : (1 - (d : ℚ) * (-1 - (p : ℚ) * c)) / (d : ℚ) = 1 / (d : ℚ) - (-1 - (p : ℚ) * c) := by
    field_simp
  rw [heq] at hdiv
  rcases hdiv with ⟨u, d', hd', he⟩
  exact ⟨u, d', hd', by simpa using he⟩

lemma PIntVal.int {p : ℕ} [Fact p.Prime] (u : ℤ) : PIntVal p (u : ℚ) (u : ZMod p) :=
  ⟨u, 1, (Fact.out : p.Prime).not_dvd_one, by simp, by simp⟩

lemma PIntVal.nat {p : ℕ} [Fact p.Prime] (n : ℕ) : PIntVal p (n : ℚ) (n : ZMod p) := by
  simpa using PIntVal.int (p := p) (n : ℤ)

lemma PIntVal.div_nat {p : ℕ} [Fact p.Prime] (u : ℤ) {d : ℕ} (hd : ¬ p ∣ d) :
    PIntVal p ((u : ℚ) / (d : ℚ)) ((u : ZMod p) / (d : ZMod p)) :=
  ⟨u, d, hd, rfl, rfl⟩

lemma PIntVal.to_PInt {p : ℕ} [Fact p.Prime] {q : ℚ} {z : ZMod p} (h : PIntVal p q z) : PInt p q := by
  rcases h with ⟨u, d, hd, hq, _⟩
  exact ⟨u, d, hd, hq⟩

lemma PIntVal.add {p : ℕ} [Fact p.Prime] {a b : ℚ} {za zb : ZMod p}
    (ha : PIntVal p a za) (hb : PIntVal p b zb) : PIntVal p (a + b) (za + zb) := by
  have hp : p.Prime := Fact.out
  rcases ha with ⟨u₁, d₁, hd₁, rfl, hz₁⟩
  rcases hb with ⟨u₂, d₂, hd₂, rfl, hz₂⟩
  refine ⟨u₁ * d₂ + u₂ * d₁, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_, ?_⟩
  · have h1 : (d₁ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₁
    have h2 : (d₂ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₂
    push_cast; field_simp
  · have h1 : (d₁ : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hd₁
    have h2 : (d₂ : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hd₂
    rw [← hz₁, ← hz₂]
    push_cast; field_simp

lemma PIntVal.sub {p : ℕ} [Fact p.Prime] {a b : ℚ} {za zb : ZMod p}
    (ha : PIntVal p a za) (hb : PIntVal p b zb) : PIntVal p (a - b) (za - zb) := by
  have hp : p.Prime := Fact.out
  rcases ha with ⟨u₁, d₁, hd₁, rfl, hz₁⟩
  rcases hb with ⟨u₂, d₂, hd₂, rfl, hz₂⟩
  refine ⟨u₁ * d₂ - u₂ * d₁, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_, ?_⟩
  · have h1 : (d₁ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₁
    have h2 : (d₂ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₂
    push_cast; field_simp
  · have h1 : (d₁ : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hd₁
    have h2 : (d₂ : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hd₂
    rw [← hz₁, ← hz₂]
    push_cast; field_simp

lemma PIntVal.mul {p : ℕ} [Fact p.Prime] {a b : ℚ} {za zb : ZMod p}
    (ha : PIntVal p a za) (hb : PIntVal p b zb) : PIntVal p (a * b) (za * zb) := by
  have hp : p.Prime := Fact.out
  rcases ha with ⟨u₁, d₁, hd₁, rfl, hz₁⟩
  rcases hb with ⟨u₂, d₂, hd₂, rfl, hz₂⟩
  refine ⟨u₁ * u₂, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_, ?_⟩
  · push_cast; ring
  · rw [← hz₁, ← hz₂]; push_cast; ring

lemma PIntVal.div_nat_right {p : ℕ} [Fact p.Prime] {a : ℚ} {za : ZMod p}
    (ha : PIntVal p a za) {d : ℕ} (hd : ¬ p ∣ d) :
    PIntVal p (a / (d : ℚ)) (za / (d : ZMod p)) := by
  have h := ha.mul (PIntVal.div_nat (p := p) 1 hd)
  simpa [div_eq_mul_inv] using h

lemma PIntVal.sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (h : ∀ x ∈ s, PIntVal p (f x) (g x)) : PIntVal p (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PIntVal.int (p := p) 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma PIntVal.hq {p n : ℕ} [Fact p.Prime] (hn : n < p) : PIntVal p (Hq n) (Hmod p n) := by
  unfold Hq Hmod
  apply PIntVal.sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  simpa [one_div] using PIntVal.div_nat (p := p) 1 (not_dvd_of_lt hk.1 (by omega))

lemma PIntVal.qeq1 {p : ℕ} [Fact p.Prime] {a b : ℚ} {z : ZMod p}
    (ha : PIntVal p a z) (hb : PIntVal p b z) : QEqMod p 1 a b := by
  have hp : p.Prime := Fact.out
  rcases ha with ⟨u₁, d₁, hd₁, rfl, hz₁⟩
  rcases hb with ⟨u₂, d₂, hd₂, rfl, hz₂⟩
  have h1q : (d₁ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₁
  have h2q : (d₂ : ℚ) ≠ 0 := p_not_dvd_ne_zero hd₂
  have h1z : (d₁ : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hd₁
  have h2z : (d₂ : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hd₂
  have hzeq : ((u₁ * d₂ - u₂ * d₁ : ℤ) : ZMod p) = 0 := by
    have h0 : (u₁ : ZMod p) / (d₁ : ZMod p) = (u₂ : ZMod p) / (d₂ : ZMod p) := hz₁.trans hz₂.symm
    have h1 : (u₁ : ZMod p) * (d₂ : ZMod p) = (u₂ : ZMod p) * (d₁ : ZMod p) := by
      rwa [div_eq_div_iff h1z h2z] at h0
    push_cast
    exact sub_eq_zero.mpr h1
  have hdvd : (p : ℤ) ∣ (u₁ * d₂ - u₂ * d₁) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzeq
  rcases hdvd with ⟨w, hw⟩
  refine ⟨w, d₁ * d₂, hp.not_dvd_mul hd₁ hd₂, ?_⟩
  have hsub : (u₁ : ℚ) / (d₁ : ℚ) - (u₂ : ℚ) / (d₂ : ℚ) =
      ((u₁ * d₂ - u₂ * d₁ : ℤ) : ℚ) / ((d₁ * d₂ : ℕ) : ℚ) := by
    push_cast; field_simp
  rw [hsub, hw]
  push_cast
  ring

-- Helper binomial identities & p-adic congruences

lemma factorial_eq_prod_range_zmod (p k : ℕ) :
    (k.factorial : ZMod p) = ∏ r ∈ Finset.range k, ((r + 1 : ℕ) : ZMod p) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]

lemma succ_mul_catalan (n : ℕ) : (n + 1) * catalan n = (2 * n).choose n := by
  rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),
      Nat.centralBinom_eq_two_mul_choose]

lemma choose_p_add_not_dvd {p j : ℕ} (hp : p.Prime) (hj : j ≤ p - 1) :
    ¬ p ∣ (p + j).choose j := by
  have h : (p + j).choose j * j.factorial = (p + j).descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  intro hdvd
  have h1 : p ∣ (p + j).descFactorial j := h ▸ dvd_mul_of_dvd_left hdvd _
  have h2 : (p + j).descFactorial j = ∏ r ∈ Finset.range j, (p + j - r) :=
    Nat.descFactorial_eq_prod_range (p + j) j
  rw [h2] at h1
  have ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp h1
  rw [Finset.mem_range] at hr
  have hsub : p + j - r = p + (j - r) := by omega
  rw [hsub] at hpr
  have h3 : p ∣ (j - r) := (Nat.dvd_add_right (dvd_refl p)).mp hpr
  have h4 := Nat.le_of_dvd (by omega) h3
  omega

lemma choose_p_add_mod_sq {p : ℕ} (hp : p.Prime) :
    ∀ j : ℕ, j ≤ p - 1 → QEqMod p 2 (((p + j).choose j : ℕ) : ℚ) (1 + (p : ℚ) * Hq j) := by
  intro j
  induction j with
  | zero =>
    intro _
    apply QEqMod.of_eq hp
    simp [Hq]
  | succ j ih =>
    intro hj
    have hj_lt : j ≤ p - 1 := by omega
    have ihj := ih hj_lt
    have hnot : ¬ p ∣ (j + 1) := not_dvd_of_lt (by omega) (by omega)
    have hrec_nat : (j + 1) * (p + j + 1).choose (j + 1) = (p + j + 1) * (p + j).choose j := by
      have h1 := Nat.choose_succ_right_eq (p + j + 1) j
      -- (p+j+1).choose (j+1) * (j+1) = (p+j+1).choose j * (p + 1)
      -- Wait: better use Nat.add_one_mul_choose_eq: (p+j+1) * (p+j).choose j = (j+1) * (p+j+1).choose (j+1)
      have h2 := Nat.add_one_mul_choose_eq (p + j) j
      linarith
    have hrec : (((p + (j + 1)).choose (j + 1) : ℕ) : ℚ) =
        (1 + (p : ℚ) / ((j + 1 : ℕ) : ℚ)) * (((p + j).choose j : ℕ) : ℚ) := by
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hq : ((j + 1 : ℕ) : ℚ) * (((p + j + 1).choose (j + 1) : ℕ) : ℚ) =
          ((p + j + 1 : ℕ) : ℚ) * (((p + j).choose j : ℕ) : ℚ) := by exact_mod_cast hrec_nat
      have h1 : p + (j + 1) = p + j + 1 := by omega
      rw [h1]
      field_simp
      push_cast at hq ⊢
      linarith
    rw [hrec]
    have hfac_pint : PInt p (1 + (p : ℚ) / ((j + 1 : ℕ) : ℚ)) :=
      (PInt.int hp 1).add hp (PInt.div_nat (p : ℤ) hnot)
    have h1 := ihj.mul_left hp hfac_pint
    have hHq_succ : Hq (j + 1) = Hq j + (1 : ℚ) / ((j + 1 : ℕ) : ℚ) := by
      unfold Hq
      have : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      ring
    have hj_lt_p : j < p := by have := hp.two_le; omega
    have h2 : QEqMod p 2 ((1 + (p : ℚ) / ((j + 1 : ℕ) : ℚ)) * (1 + (p : ℚ) * Hq j))
        (1 + (p : ℚ) * Hq (j + 1)) := by
      rw [hHq_succ]
      apply QEqMod.of_mul_p_sq ((PInt_Hq hp hj_lt_p).div_nat_right hp hnot)
      ring
    exact h1.trans hp h2

lemma choose_p_add_one_add_mod_p {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j ≤ p - 2) :
    (((p + 1 + j).choose j : ℕ) : ZMod p) = ((j + 1 : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have h1 : (p + 1 + j).choose j * j.factorial = (p + 1 + j).descFactorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have h2 : (j + 1) * j.factorial = (j + 1).descFactorial j := by
    have : (j + 1).choose j * j.factorial = (j + 1).descFactorial j := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    simpa [Nat.choose_succ_self_right] using this
  have hfac_ne : (j.factorial : ZMod p) ≠ 0 := by
    apply p_not_dvd_zmod_ne_zero
    intro hd
    have := hp.dvd_factorial.mp hd
    omega
  apply mul_right_cancel₀ hfac_ne
  have h1z : (((p + 1 + j).choose j : ℕ) : ZMod p) * (j.factorial : ZMod p) =
      (((p + 1 + j).descFactorial j : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, h1]
  have h2z : ((j + 1 : ℕ) : ZMod p) * (j.factorial : ZMod p) =
      (((j + 1).descFactorial j : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, h2]
  rw [h1z, h2z, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  push_cast
  apply Finset.prod_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  have hsub : p + 1 + j - r = p + (j + 1 - r) := by omega
  rw [hsub]
  simp

lemma choose_p_add_one_add_not_dvd {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {j : ℕ} (hj : j ≤ p - 2) :
    ¬ p ∣ (p + 1 + j).choose j := by
  intro hd
  have h0 : (((p + 1 + j).choose j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  rw [choose_p_add_one_add_mod_p hj] at h0
  have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
    p_not_dvd_zmod_ne_zero (not_dvd_of_lt (by omega) (by omega))
  exact hne h0

lemma choose_p_sub_one_mod_p {p k : ℕ} [Fact p.Prime] (hk : k ≤ p - 1) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have h1 : (p - 1).choose k * k.factorial = (p - 1).descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hfac_ne : (k.factorial : ZMod p) ≠ 0 := by
    apply p_not_dvd_zmod_ne_zero
    intro hd
    have := hp.dvd_factorial.mp hd
    omega
  apply mul_right_cancel₀ hfac_ne
  have h1z : (((p - 1).choose k : ℕ) : ZMod p) * (k.factorial : ZMod p) =
      (((p - 1).descFactorial k : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, h1]
  rw [h1z, Nat.descFactorial_eq_prod_range, factorial_eq_prod_range_zmod]
  have hpow : (-1 : ZMod p) ^ k = ∏ _r ∈ Finset.range k, (-1 : ZMod p) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_mul_distrib, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  have hsub : ((p - 1 - r : ℕ) : ZMod p) = -((r + 1 : ℕ) : ZMod p) := by
    have : p - 1 - r + (r + 1) = p := by omega
    have hz : ((p - 1 - r : ℕ) : ZMod p) + ((r + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
      rw [← Nat.cast_add, this]
    rw [ZMod.natCast_self] at hz
    linear_combination hz
  rw [hsub]
  ring

lemma choose_mul_choose_dvd_p {p i j k : ℕ} (hp : p.Prime)
    (hi : i ≤ p - 1) (hj : j ≤ p - 1) (hk1 : p ≤ k) (hk2 : k ≤ i + j) :
    p ∣ k.choose j * j.choose (k - i) := by
  have hp2 := hp.two_le
  have hkj : j ≤ k := by omega
  have hki : k - i ≤ j := by omega
  have h1 : k.choose j * j.choose (k - i) *
      ((k - j).factorial * (k - i).factorial * (i + j - k).factorial) = k.factorial := by
    have hch1 := Nat.choose_mul_factorial_mul_factorial hkj
    have hch2 := Nat.choose_mul_factorial_mul_factorial hki
    have hsub : j - (k - i) = i + j - k := by omega
    rw [hsub] at hch2
    calc k.choose j * j.choose (k - i) *
          ((k - j).factorial * (k - i).factorial * (i + j - k).factorial)
        = k.choose j * (j.choose (k - i) * (k - i).factorial * (i + j - k).factorial) *
            (k - j).factorial := by ring
      _ = k.choose j * j.factorial * (k - j).factorial := by rw [hch2]
      _ = k.factorial := hch1
  have hdvd_k : p ∣ k.factorial := hp.dvd_factorial.mpr hk1
  rw [← h1] at hdvd_k
  have hnot : ¬ p ∣ (k - j).factorial * (k - i).factorial * (i + j - k).factorial := by
    apply hp.not_dvd_mul
    · apply hp.not_dvd_mul
      · intro h; have := hp.dvd_factorial.mp h; omega
      · intro h; have := hp.dvd_factorial.mp h; omega
    · intro h; have := hp.dvd_factorial.mp h; omega
  exact (hp.dvd_mul.mp hdvd_k).resolve_right hnot

lemma centralBinom_dvd_p_of_half_lt {p j : ℕ} (hp : p.Prime)
    (hj1 : p / 2 < j) (hj2 : j ≤ p - 1) : p ∣ (2 * j).choose j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  have hsub : 2 * j - j = j := by omega
  rw [hsub] at h1
  have hdvd : p ∣ (2 * j).factorial := hp.dvd_factorial.mpr (by omega)
  rw [← h1] at hdvd
  have hnot : ¬ p ∣ j.factorial := fun h => by have := hp.dvd_factorial.mp h; omega
  exact ((hp.dvd_mul.mp hdvd).resolve_right hnot |> hp.dvd_mul.mp).resolve_right hnot

lemma catalan_p_sub_one_mod_p {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hbab : ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2]) :
    (catalan (p - 1) : ZMod p) = -1 := by
  have h1 : p * catalan (p - 1) = (2 * (p - 1)).choose (p - 1) := by
    have := succ_mul_catalan (p - 1)
    have hpe : p - 1 + 1 = p := by omega
    rwa [hpe] at this
  have h2 : (2 * p - 1) * (2 * (p - 1)).choose (p - 1) = p * (2 * p - 1).choose (p - 1) := by
    have hch := Nat.add_one_mul_choose_eq (2 * p - 2) (p - 1)
    have ha : 2 * p - 2 + 1 = 2 * p - 1 := by omega
    have hb : p - 1 + 1 = p := by omega
    have hc : 2 * (p - 1) = 2 * p - 2 := by omega
    have hsym : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
      rw [← Nat.choose_symm (show p ≤ 2 * p - 1 by omega)]
      congr 1; omega
    rw [ha, hb, hsym] at hch
    rw [hc]
    linarith
  have h3 : (2 * p - 1) * catalan (p - 1) = (2 * p - 1).choose (p - 1) := by
    have hp0 : p ≠ 0 := by omega
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
    calc p * ((2 * p - 1) * catalan (p - 1))
        = (2 * p - 1) * (p * catalan (p - 1)) := by ring
      _ = (2 * p - 1) * (2 * (p - 1)).choose (p - 1) := by rw [h1]
      _ = p * (2 * p - 1).choose (p - 1) := h2
  have hbab_p : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) = 1 := by
    have hmod : ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
      hbab.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    simpa using hz
  have h3z : ((2 * p - 1 : ℕ) : ZMod p) * (catalan (p - 1) : ZMod p) = 1 := by
    have : (((2 * p - 1) * catalan (p - 1) : ℕ) : ZMod p) = 1 := by rw [h3]; exact hbab_p
    simpa using this
  have h2pm1 : ((2 * p - 1 : ℕ) : ZMod p) = -1 := by
    have : 2 * p - 1 + 1 = 2 * p := by omega
    have hz : ((2 * p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = ((2 * p : ℕ) : ZMod p) := by
      rw [← Nat.cast_add, this]
    simp at hz
    linear_combination hz
  rw [h2pm1] at h3z
  linear_combination -h3z

-- Equation (dnew-1): sum_{k=0}^{p-1} C(k, i) * C(k, j) == p * (-1)^(i+j) / ((i+j+1) * C(i+j, j)) [mod p^2]
lemma dnew_1 {p i j : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (h_riordan : ∑ k ∈ Finset.range p, (k.choose i : ℤ) * (k.choose j : ℤ) =
      ∑ l ∈ Finset.range (j + 1), ((i + l).choose j : ℤ) * (j.choose l : ℤ) * (p.choose (i + l + 1) : ℤ))
    (h_pfrac : ∑ l ∈ Finset.range (j + 1),
      ((-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) =
      (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)))
    (hi : i ≤ p - 1) (hj : j ≤ p - 1) :
    QEqMod p 2 (∑ k ∈ Finset.range p, (k.choose i : ℚ) * (k.choose j : ℚ))
      ((p : ℚ) * (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ))) := by
  have hp : p.Prime := Fact.out
  have h1 : (∑ k ∈ Finset.range p, (k.choose i : ℚ) * (k.choose j : ℚ)) =
      ∑ l ∈ Finset.range (j + 1),
        ((i + l).choose j : ℚ) * (j.choose l : ℚ) * (p.choose (i + l + 1) : ℚ) := by
    exact_mod_cast h_riordan
  rw [h1]
  have h2 : (p : ℚ) * (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) =
      ∑ l ∈ Finset.range (j + 1),
        ((i + l).choose j : ℚ) * (j.choose l : ℚ) * ((p : ℚ) * (-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) := by
    have : (p : ℚ) * (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) =
        (p : ℚ) * ((-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ))) := by ring
    rw [this, ← h_pfrac, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h2]
  apply QEqMod.sum hp
  intro l hl
  rw [Finset.mem_range] at hl
  set k := i + l with hk_def
  by_cases hkp : k ≤ p - 1
  · by_cases hkeq : k = p - 1
    · have hp1 : k + 1 = p := by omega
      have hp_ch : p.choose (k + 1) = 1 := by rw [hp1, Nat.choose_self]
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      have hev : Even k := by rw [Nat.even_iff]; omega
      have hpow1 : (-1 : ℚ) ^ k = 1 := hev.neg_one_pow
      apply QEqMod.of_eq hp
      rw [hp_ch, hp1, hpow1]
      have hpne : (p : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
    · have hnot : ¬ p ∣ (k + 1) := not_dvd_of_lt (by omega) (by omega)
      have hch_nat : (k + 1) * p.choose (k + 1) = p * (p - 1).choose k := by
        have := Nat.add_one_mul_choose_eq (p - 1) k
        have hp_eq : p - 1 + 1 = p := by omega
        rw [hp_eq] at this
        linarith
      have hch_q : (p.choose (k + 1) : ℚ) = (p : ℚ) * (((p - 1).choose k : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hq : ((k + 1 : ℕ) : ℚ) * (p.choose (k + 1) : ℚ) =
            (p : ℚ) * ((p - 1).choose k : ℚ) := by exact_mod_cast hch_nat
        field_simp
        linarith
      rw [hch_q]
      have hmul_eq : (p : ℚ) * (-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) =
          (p : ℚ) * ((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ)) := by ring
      rw [hmul_eq]
      apply QEqMod.mul_left hp (PInt.mul hp (PInt.nat hp _) (PInt.nat hp _))
      apply QEqMod.mul_p
      apply QEqMod.div_nat hp hnot
      have hz : ((((p - 1).choose k : ℤ)) : ZMod p) = (((-1 : ℤ) ^ k : ℤ) : ZMod p) := by
        push_cast
        exact choose_p_sub_one_mod_p hkp
      have hmod : ((p - 1).choose k : ℤ) ≡ (-1 : ℤ) ^ k [ZMOD (p : ℤ) ^ 1] := by
        rw [pow_one]
        exact (ZMod.intCast_eq_intCast_iff _ _ p).mp hz
      simpa using QEqMod.of_int_modEq hp hmod
  · have hch0 : p.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hnot : ¬ p ∣ (k + 1) := by
      intro hd
      have hle : k + 1 ≤ 2 * p - 1 := by omega
      have hge : p + 1 ≤ k + 1 := by omega
      rcases hd with ⟨m, hm⟩
      have hm1 : 2 ≤ m := by nlinarith
      have hm2 : p * 2 ≤ p * m := Nat.mul_le_mul_left p hm1
      omega
    have hdvd : p ∣ k.choose j * j.choose l := by
      have hl_eq : l = k - i := by omega
      rw [hl_eq]
      exact choose_mul_choose_dvd_p hp hi hj (by omega) (by omega)
    rcases hdvd with ⟨w, hw⟩
    rw [hch0, Nat.cast_zero, mul_zero]
    refine ⟨-((-1 : ℤ) ^ k * (w : ℤ)), k + 1, hnot, ?_⟩
    have hmul : ((k.choose j : ℚ) * (j.choose l : ℚ)) = ((p * w : ℕ) : ℚ) := by
      exact_mod_cast hw
    have hrew : (k.choose j : ℚ) * (j.choose l : ℚ) * ((p : ℚ) * (-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ)) =
        (((k.choose j : ℚ) * (j.choose l : ℚ)) * (p : ℚ) * (-1 : ℚ) ^ k) / ((k + 1 : ℕ) : ℚ) := by ring
    rw [zero_sub, hrew, hmul]
    push_cast
    ring

-- PART I: Sun 2022 eq. (a-1): sum_{k=0}^{p-1} (2k+1) M_k^2 == 12*p*(p/3) [ZMOD p^2]

lemma M_p_sub_one_mod_p {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (h_alt : (M (p - 1) : ℤ) = ∑ k ∈ Finset.range p,
      (-1 : ℤ) ^ ((p - 1) + k) * ((p - 1).choose k : ℤ) * (catalan (k + 1) : ℤ))
    (hbab : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2])
    (hcat : 2 * ∑ k ∈ Finset.range p, (catalan k : ℤ) ≡ 3 * jacobiSym (p : ℤ) 3 - 1 [ZMOD (p : ℤ) ^ 2]) :
    (M (p - 1) : ZMod p) = (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero (not_dvd_of_lt (k := 2) (by omega) (by omega))
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpeven : Even (p - 1) := by
    rw [Nat.even_iff]; omega
  have hM : (M (p - 1) : ZMod p) = ∑ k ∈ Finset.range p, (catalan (k + 1) : ZMod p) := by
    have hz : ((M (p - 1) : ℤ) : ZMod p) =
        ∑ k ∈ Finset.range p, ((-1 : ℤ) ^ ((p - 1) + k) * ((p - 1).choose k : ℤ) * (catalan (k + 1) : ℤ) : ZMod p) := by
      rw [h_alt]; push_cast; rfl
    simp only [Int.cast_natCast] at hz
    rw [hz]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hch := choose_p_sub_one_mod_p (p := p) (k := k) (by omega)
    push_cast
    rw [hch, pow_add, hpeven.neg_one_pow, one_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hshift : ∑ k ∈ Finset.range p, (catalan (k + 1) : ZMod p) =
      (∑ k ∈ Finset.range p, (catalan k : ZMod p)) - 1 + (catalan p : ZMod p) := by
    have h1 := Finset.sum_range_succ (fun k => (catalan k : ZMod p)) p
    have h2 := Finset.sum_range_succ' (fun k => (catalan k : ZMod p)) p
    rw [catalan_zero] at h2
    push_cast at h2
    linear_combination h1 - h2
  have hcat_p : (catalan p : ZMod p) = 2 := by
    have hsc := succ_mul_catalan p
    have hscz : ((p + 1 : ℕ) : ZMod p) * (catalan p : ZMod p) = (((2 * p).choose p : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, hsc]
    have hbab_p : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
      have hmod : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ)] :=
        hbab.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
      simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    rw [hbab_p] at hscz
    simp at hscz
    exact hscz
  have hcat_sum : (2 : ZMod p) * ∑ k ∈ Finset.range p, (catalan k : ZMod p) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1 := by
    have hmod := hcat.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    simpa using hz
  rw [hM, hshift, hcat_p]
  field_simp
  linear_combination hcat_sum

lemma M_p_mod_sq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hbab : ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2])
    (hcat : 2 * ∑ k ∈ Finset.range p, (catalan k : ℤ) ≡ 3 * jacobiSym (p : ℤ) 3 - 1 [ZMOD (p : ℤ) ^ 2])
    (hbnew4 : ∑ k ∈ Finset.Icc 1 (p - 1), (((2 * k).choose k : ZMod p) / (k : ZMod p)) = 0) :
    QEqMod p 2 (M p : ℚ) (1 + (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) / 4) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero (not_dvd_of_lt (k := 2) (by omega) (by omega))
  have hp5 : 5 ≤ p := by have := hp.eq_two_or_odd; omega
  have h4not : ¬ p ∣ 4 := not_dvd_of_lt (k := 4) (by norm_num) (by omega)
  have hMdef : (M p : ℚ) = 1 + ∑ j ∈ Finset.Icc 1 (p / 2),
      (p.choose (2 * j) : ℚ) * (catalan j : ℚ) := by
    unfold M
    have hr : Finset.range (p / 2 + 1) = insert 0 (Finset.Icc 1 (p / 2)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [catalan_zero]
  rw [hMdef]
  have hterm : ∀ j ∈ Finset.Icc 1 (p / 2),
      QEqMod p 2 ((p.choose (2 * j) : ℚ) * (catalan j : ℚ))
        ((p : ℚ) * (-(catalan j : ℚ) / ((2 * j : ℕ) : ℚ))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h2j_lt : 2 * j < p := by omega
    have hnot2j : ¬ p ∣ (2 * j) := not_dvd_of_lt (by omega) h2j_lt
    have hch_nat : (2 * j) * p.choose (2 * j) = p * (p - 1).choose (2 * j - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (p - 1) (2 * j - 1)
      have ha : p - 1 + 1 = p := by omega
      have hb : 2 * j - 1 + 1 = 2 * j := by omega
      rw [ha, hb] at h1
      linarith
    have hch_q : (p.choose (2 * j) : ℚ) * (catalan j : ℚ) =
        (p : ℚ) * ((((p - 1).choose (2 * j - 1) : ℚ) * (catalan j : ℚ)) / ((2 * j : ℕ) : ℚ)) := by
      have hne : ((2 * j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq : ((2 * j : ℕ) : ℚ) * (p.choose (2 * j) : ℚ) =
          (p : ℚ) * ((p - 1).choose (2 * j - 1) : ℚ) := by exact_mod_cast hch_nat
      field_simp
      linear_combination (catalan j : ℚ) * hq
    rw [hch_q]
    apply QEqMod.mul_p
    have hval1 : PIntVal p ((((p - 1).choose (2 * j - 1) : ℚ) * (catalan j : ℚ)) / ((2 * j : ℕ) : ℚ))
        (-((catalan j : ZMod p) / ((2 * j : ℕ) : ZMod p))) := by
      have h1 := ((PIntVal.nat (p := p) ((p - 1).choose (2 * j - 1))).mul
        (PIntVal.nat (p := p) (catalan j))).div_nat_right hnot2j
      have hodd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
      have hchz := choose_p_sub_one_mod_p (p := p) (k := 2 * j - 1) (by omega)
      rw [hchz, hodd.neg_one_pow] at h1
      simpa [neg_div] using h1
    have hval2 : PIntVal p (-(catalan j : ℚ) / ((2 * j : ℕ) : ℚ))
        (-((catalan j : ZMod p) / ((2 * j : ℕ) : ZMod p))) := by
      simpa [neg_div] using PIntVal.div_nat (p := p) (-(catalan j : ℤ)) hnot2j
    exact hval1.qeq1 hval2
  have hsum1 := QEqMod.sum hp (Finset.Icc 1 (p / 2)) _ _ hterm
  rw [← Finset.mul_sum] at hsum1
  -- Evaluate sum_{j=1}^{p/2} -(catalan j) / (2 * j) in ZMod p!
  have hsum_val : PIntVal p (∑ j ∈ Finset.Icc 1 (p / 2), -(catalan j : ℚ) / ((2 * j : ℕ) : ℚ))
      ((3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 4) := by
    have h1 : PIntVal p (∑ j ∈ Finset.Icc 1 (p / 2), -(catalan j : ℚ) / ((2 * j : ℕ) : ℚ))
        (∑ j ∈ Finset.Icc 1 (p / 2), -((catalan j : ZMod p) / ((2 * j : ℕ) : ZMod p))) := by
      apply PIntVal.sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      simpa [neg_div] using PIntVal.div_nat (p := p) (-(catalan j : ℤ))
        (not_dvd_of_lt (k := 2 * j) (by omega) (by omega))
    have hzeq : (∑ j ∈ Finset.Icc 1 (p / 2), -((catalan j : ZMod p) / ((2 * j : ℕ) : ZMod p))) =
        (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 4 := by
      have hsplit : ∀ j ∈ Finset.Icc 1 (p / 2),
          -((catalan j : ZMod p) / ((2 * j : ℕ) : ZMod p)) =
          (1 / 2 : ZMod p) * ((catalan j : ZMod p) - (((2 * j).choose j : ZMod p) / (j : ZMod p))) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hjne : (j : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero (not_dvd_of_lt hj.1 (by omega))
        have hj1ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
          p_not_dvd_zmod_ne_zero (not_dvd_of_lt (by omega) (by omega))
        have hsc : ((j + 1 : ℕ) : ZMod p) * (catalan j : ZMod p) = ((2 * j).choose j : ZMod p) := by
          rw [← Nat.cast_mul, succ_mul_catalan j]
        push_cast at hsc ⊢
        field_simp
        linear_combination -hsc
      rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hzero_cb : ∑ j ∈ Finset.Icc 1 (p / 2), (((2 * j).choose j : ZMod p) / (j : ZMod p)) = 0 := by
        rw [← hbnew4]
        apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : p / 2 ≤ p - 1))
        intro j hj hnot
        rw [Finset.mem_Icc] at hj hnot
        have hdvd := centralBinom_dvd_p_of_half_lt hp (by omega) hj.2
        have h0 : (((2 * j).choose j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        simp [h0]
      have hcat_half : ∑ j ∈ Finset.Icc 1 (p / 2), (catalan j : ZMod p) =
          ∑ j ∈ Finset.range p, (catalan j : ZMod p) := by
        have hrange : Finset.range p =
            insert 0 (insert (p - 1) (Finset.Icc 1 (p - 2))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
        rw [catalan_zero, catalan_p_sub_one_mod_p hp3 hbab]
        have hsub : ∑ j ∈ Finset.Icc 1 (p - 2), (catalan j : ZMod p) =
            ∑ j ∈ Finset.Icc 1 (p / 2), (catalan j : ZMod p) := by
          symm
          apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega))
          intro j hj hnot
          rw [Finset.mem_Icc] at hj hnot
          have hj1ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
            p_not_dvd_zmod_ne_zero (not_dvd_of_lt (by omega) (by omega))
          have hsc : ((j + 1 : ℕ) : ZMod p) * (catalan j : ZMod p) = ((2 * j).choose j : ZMod p) := by
            rw [← Nat.cast_mul, succ_mul_catalan j]
          have hdvd := centralBinom_dvd_p_of_half_lt hp (j := j) (by omega) (by omega)
          have h0 : (((2 * j).choose j : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
          rw [h0] at hsc
          exact (mul_eq_zero.mp hsc).resolve_left hj1ne
        rw [hsub]
        ring
      have hcat_sum : (2 : ZMod p) * ∑ k ∈ Finset.range p, (catalan k : ZMod p) =
          3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1 := by
        have hmod := hcat.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
        simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
      rw [hzero_cb, sub_zero, hcat_half]
      have h4ne : (4 : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero h4not
      have h12 : (1 / 2 : ZMod p) * ∑ j ∈ Finset.range p, (catalan j : ZMod p) =
          ((2 : ZMod p) * ∑ j ∈ Finset.range p, (catalan j : ZMod p)) / 4 := by
        field_simp; ring
      rw [h12, hcat_sum]
    rwa [hzeq] at h1
  have hrhs_val : PIntVal p ((3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) / 4)
      ((3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 4) := by
    simpa using PIntVal.div_nat (p := p) (3 * jacobiSym (p : ℤ) 3 - 1) h4not
  have hsum2 : QEqMod p 2 ((p : ℚ) * ∑ j ∈ Finset.Icc 1 (p / 2), -(catalan j : ℚ) / ((2 * j : ℕ) : ℚ))
      ((p : ℚ) * ((3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) / 4)) :=
    (hsum_val.qeq1 hrhs_val).mul_p
  have htot := (QEqMod.refl hp 1).add hp (hsum1.trans hp hsum2)
  have hrw : 1 + (p : ℚ) * ((3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) / 4) =
      1 + (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) / 4 := by ring
  rwa [hrw] at htot

lemma sum_two_k_plus_one_M_sq_mod_sq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (h_tele : 4 * ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 =
      (-4 - 20 * (p : ℤ) - 17 * (p : ℤ) ^ 2 - 4 * (p : ℤ) ^ 3) * (M p : ℤ) ^ 2 +
      (36 * (p : ℤ) + 66 * (p : ℤ) ^ 2 + 24 * (p : ℤ) ^ 3) * (M p : ℤ) * (M (p - 1) : ℤ) +
      (-45 * (p : ℤ) ^ 2 - 36 * (p : ℤ) ^ 3) * (M (p - 1) : ℤ) ^ 2 + 4)
    (hMp : QEqMod p 2 (M p : ℚ) (1 + (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) / 4))
    (hMp1 : (M (p - 1) : ZMod p) = (3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2) :
    ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 ≡
      12 * (p : ℤ) * jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by have := hp.eq_two_or_odd; omega
  have h4not : ¬ p ∣ 4 := not_dvd_of_lt (k := 4) (by norm_num) (by omega)
  have h2not : ¬ p ∣ 2 := not_dvd_of_lt (k := 2) (by norm_num) (by omega)
  set chi : ℚ := (jacobiSym (p : ℤ) 3 : ℚ)
  have hMp_pint : PInt p (M p : ℚ) := PInt.nat hp (M p)
  have hMp_rhs_pint : PInt p (1 + (p : ℚ) * (3 * chi - 1) / 4) := by
    have : 1 + (p : ℚ) * (3 * chi - 1) / 4 =
        ((4 + (p : ℤ) * (3 * jacobiSym (p : ℤ) 3 - 1) : ℤ) : ℚ) / (4 : ℕ) := by
      push_cast; ring
    rw [this]
    exact PInt.div_nat _ h4not
  have hMp_sq : QEqMod p 2 ((M p : ℚ) ^ 2) (1 + (p : ℚ) * (3 * chi - 1) / 2) := by
    have hsq := hMp.mul hp hMp_pint hMp_rhs_pint hMp
    have hsimp : QEqMod p 2 ((1 + (p : ℚ) * (3 * chi - 1) / 4) * (1 + (p : ℚ) * (3 * chi - 1) / 4))
        (1 + (p : ℚ) * (3 * chi - 1) / 2) := by
      have hc : PInt p (((3 * jacobiSym (p : ℤ) 3 - 1) ^ 2 : ℤ) / (16 : ℕ)) :=
        PInt.div_nat _ (hp.not_dvd_mul h4not h4not)
      apply QEqMod.of_mul_p_sq hc
      push_cast; ring
    simpa [sq] using hsq.trans hp hsimp
  have hMp1_q1 : QEqMod p 1 (M (p - 1) : ℚ) ((3 * chi + 1) / 2) := by
    have hv1 : PIntVal p (M (p - 1) : ℚ) ((3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2) := by
      rw [← hMp1]; exact PIntVal.nat (p := p) (M (p - 1))
    have hv2 : PIntVal p ((3 * chi + 1) / 2) ((3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) / 2) := by
      simpa using PIntVal.div_nat (p := p) (3 * jacobiSym (p : ℤ) 3 + 1) h2not
    exact hv1.qeq1 hv2
  have hMp_q1 : QEqMod p 1 (M p : ℚ) 1 := by
    have hw := hMp.weaken_2_to_1
    have h0 : QEqMod p 1 (1 + (p : ℚ) * (3 * chi - 1) / 4) 1 := by
      refine ⟨3 * jacobiSym (p : ℤ) 3 - 1, 4, h4not, ?_⟩
      push_cast; ring
    exact hw.trans hp h0
  have hprod_q1 : QEqMod p 1 ((M p : ℚ) * (M (p - 1) : ℚ)) ((3 * chi + 1) / 2) := by
    have h := hMp_q1.mul hp hMp_pint (by simpa using PInt.div_nat (p := p) (3 * jacobiSym (p : ℤ) 3 + 1) h2not) hMp1_q1
    simpa using h
  -- Reduce the telescoping identity mod p^2 in ℚ
  have htele_q : (4 : ℚ) * (∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 : ℤ) =
      (-4 - 20 * (p : ℚ) - 17 * (p : ℚ) ^ 2 - 4 * (p : ℚ) ^ 3) * (M p : ℚ) ^ 2 +
      (36 * (p : ℚ) + 66 * (p : ℚ) ^ 2 + 24 * (p : ℚ) ^ 3) * (M p : ℚ) * (M (p - 1) : ℚ) +
      (-45 * (p : ℚ) ^ 2 - 36 * (p : ℚ) ^ 3) * (M (p - 1) : ℚ) ^ 2 + 4 := by
    exact_mod_cast h_tele
  have hT1 : QEqMod p 2 ((-4 - 20 * (p : ℚ) - 17 * (p : ℚ) ^ 2 - 4 * (p : ℚ) ^ 3) * (M p : ℚ) ^ 2)
      (-4 - 20 * (p : ℚ) - 2 * (p : ℚ) * (3 * chi - 1)) := by
    have hcoeff : QEqMod p 2 (-4 - 20 * (p : ℚ) - 17 * (p : ℚ) ^ 2 - 4 * (p : ℚ) ^ 3) (-4 - 20 * (p : ℚ)) := by
      apply QEqMod.of_mul_p_sq ((PInt.int hp (-17)).sub hp ((PInt.int hp 4).mul hp (PInt.nat hp p)))
      ring
    have hm := hcoeff.mul hp
      (by have : PInt p (-4 - 20 * (p : ℚ) - 17 * (p : ℚ) ^ 2 - 4 * (p : ℚ) ^ 3) := by
            have : -4 - 20 * (p : ℚ) - 17 * (p : ℚ) ^ 2 - 4 * (p : ℚ) ^ 3 =
                ((-4 - 20 * (p : ℤ) - 17 * (p : ℤ) ^ 2 - 4 * (p : ℤ) ^ 3 : ℤ) : ℚ) := by push_cast; ring
            rw [this]; exact PInt.int hp _
          exact this)
      (by have : 1 + (p : ℚ) * (3 * chi - 1) / 2 =
            ((2 + (p : ℤ) * (3 * jacobiSym (p : ℤ) 3 - 1) : ℤ) : ℚ) / (2 : ℕ) := by push_cast; ring
          rw [this]; exact PInt.div_nat _ h2not)
      hMp_sq
    have hdrop : QEqMod p 2 ((-4 - 20 * (p : ℚ)) * (1 + (p : ℚ) * (3 * chi - 1) / 2))
        (-4 - 20 * (p : ℚ) - 2 * (p : ℚ) * (3 * chi - 1)) := by
      apply QEqMod.of_mul_p_sq (PInt.int hp (-10 * (3 * jacobiSym (p : ℤ) 3 - 1)))
      push_cast; ring
    exact hm.trans hp hdrop
  have hT2 : QEqMod p 2 ((36 * (p : ℚ) + 66 * (p : ℚ) ^ 2 + 24 * (p : ℚ) ^ 3) * (M p : ℚ) * (M (p - 1) : ℚ))
      (18 * (p : ℚ) * (3 * chi + 1)) := by
    have hdrop : QEqMod p 2 ((36 * (p : ℚ) + 66 * (p : ℚ) ^ 2 + 24 * (p : ℚ) ^ 3) * (M p : ℚ) * (M (p - 1) : ℚ))
        (36 * ((p : ℚ) * ((M p : ℚ) * (M (p - 1) : ℚ)))) := by
      have hc : PInt p ((66 + 24 * (p : ℚ)) * (M p : ℚ) * (M (p - 1) : ℚ)) :=
        ((PInt.int hp 66).add hp ((PInt.int hp 24).mul hp (PInt.nat hp p))).mul hp hMp_pint |>.mul hp (PInt.nat hp (M (p - 1)))
      apply QEqMod.of_mul_p_sq hc
      ring
    have hm := hprod_q1.mul_p.mul_left hp (PInt.int hp 36)
    have hrew : (36 : ℚ) * ((p : ℚ) * ((3 * chi + 1) / 2)) = 18 * (p : ℚ) * (3 * chi + 1) := by ring
    push_cast at hm
    rw [hrew] at hm
    exact hdrop.trans hp hm
  have hT3 : QEqMod p 2 ((-45 * (p : ℚ) ^ 2 - 36 * (p : ℚ) ^ 3) * (M (p - 1) : ℚ) ^ 2) 0 := by
    have hc : PInt p ((-45 - 36 * (p : ℚ)) * (M (p - 1) : ℚ) ^ 2) := by
      have : (-45 - 36 * (p : ℚ)) * (M (p - 1) : ℚ) ^ 2 =
          (((-45 - 36 * (p : ℤ)) * (M (p - 1) : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
      rw [this]; exact PInt.int hp _
    apply QEqMod.of_mul_p_sq hc
    ring
  have hall : QEqMod p 2 ((4 : ℚ) * (∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 : ℤ))
      (48 * (p : ℚ) * chi) := by
    rw [htele_q]
    have hsum := ((hT1.add hp hT2).add hp hT3).add hp (QEqMod.refl hp 4)
    have hring : (-4 - 20 * (p : ℚ) - 2 * (p : ℚ) * (3 * chi - 1)) +
        18 * (p : ℚ) * (3 * chi + 1) + 0 + 4 = 48 * (p : ℚ) * chi := by ring
    rwa [hring] at hsum
  have hdiv := hall.div_nat hp h4not
  have hsimp_l : (4 : ℚ) * ((∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 : ℤ) : ℚ) / (4 : ℕ) =
      ((∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 : ℤ) : ℚ) := by
    norm_num
  have hsimp_r : 48 * (p : ℚ) * chi / (4 : ℕ) = ((12 * (p : ℤ) * jacobiSym (p : ℤ) 3 : ℤ) : ℚ) := by
    push_cast; ring
  rw [hsimp_l, hsimp_r] at hdiv
  exact hdiv.to_int_modEq hp

-- PART II: Section 4 of Ji-Cai Liu (d-9 through d-23)

lemma S_rat_eq {i j : ℕ}
    (hS_mul : ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ)) :
    (S i j : ℚ) = ((2 * i).choose i : ℚ) * ((2 * j).choose j : ℚ) / ((i + j).choose i : ℚ) := by
  have hpos : 0 < (i + j).choose i := Nat.choose_pos (by omega)
  have hne : ((i + j).choose i : ℚ) ≠ 0 := by positivity
  have hq : ((i + j).choose i : ℚ) * (S i j : ℚ) = ((2 * i).choose i : ℚ) * ((2 * j).choose j : ℚ) := by
    exact_mod_cast hS_mul
  field_simp
  linarith

lemma eq_d9 (i j : ℕ)
    (hS_mul : (((i + 1) + (j + 1)).choose (i + 1) : ℤ) * S (i + 1) (j + 1) =
      ((2 * (i + 1)).choose (i + 1) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ)) :
    (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) =
      ((i + j + 2 : ℕ) : ℚ) * (S (i + 1) (j + 1) : ℚ) /
        (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ) * ((j + 2 : ℕ) : ℚ)) := by
  rw [S_rat_eq hS_mul]
  have hci : ((i + 2 : ℕ) : ℚ) * (catalan (i + 1) : ℚ) = ((2 * (i + 1)).choose (i + 1) : ℚ) := by
    exact_mod_cast succ_mul_catalan (i + 1)
  have hcj : ((j + 2 : ℕ) : ℚ) * (catalan (j + 1) : ℚ) = ((2 * (j + 1)).choose (j + 1) : ℚ) := by
    exact_mod_cast succ_mul_catalan (j + 1)
  have hch_nat : (i + 1) * (j + 1) * ((i + 1) + (j + 1)).choose (i + 1) =
      (i + j + 1) * (i + j + 2) * (i + j).choose j := by
    have h1 := Nat.add_one_mul_choose_eq (i + j + 1) i
    have h2 := Nat.add_one_mul_choose_eq (i + j) j
    have hsym1 : (i + j + 1).choose i = (i + j + 1).choose (j + 1) := by
      rw [← Nat.choose_symm (show i ≤ i + j + 1 by omega)]
      congr 1; omega
    have h3 : (i + 1) + (j + 1) = i + j + 1 + 1 := by omega
    rw [h3]
    have h1' : (i + 1) * (i + j + 1 + 1).choose (i + 1) = (i + j + 1 + 1) * (i + j + 1).choose i := by linarith
    have h2' : (j + 1) * (i + j + 1).choose (j + 1) = (i + j + 1) * (i + j).choose j := by linarith
    calc (i + 1) * (j + 1) * (i + j + 1 + 1).choose (i + 1)
        = (j + 1) * ((i + 1) * (i + j + 1 + 1).choose (i + 1)) := by ring
      _ = (j + 1) * ((i + j + 1 + 1) * (i + j + 1).choose i) := by rw [h1']
      _ = (i + j + 2) * ((j + 1) * (i + j + 1).choose (j + 1)) := by rw [hsym1]; ring
      _ = (i + j + 2) * ((i + j + 1) * (i + j).choose j) := by rw [h2']
      _ = (i + j + 1) * (i + j + 2) * (i + j).choose j := by ring
  have hch_q : ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * (((i + 1) + (j + 1)).choose (i + 1) : ℚ) =
      ((i + j + 1 : ℕ) : ℚ) * ((i + j + 2 : ℕ) : ℚ) * ((i + j).choose j : ℚ) := by
    exact_mod_cast hch_nat
  have hpos1 : 0 < (i + j).choose j := Nat.choose_pos (by omega)
  have hpos2 : 0 < ((i + 1) + (j + 1)).choose (i + 1) := Nat.choose_pos (by omega)
  have hne1 : ((i + j).choose j : ℚ) ≠ 0 := by positivity
  have hne2 : (((i + 1) + (j + 1)).choose (i + 1) : ℚ) ≠ 0 := by positivity
  have hnei1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hnej1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hnei2 : ((i + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hnej2 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hneij1 : ((i + j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hneij2 : ((i + j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← hci, ← hcj]
  field_simp
  have : ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * (((i + 1) + (j + 1)).choose (i + 1) : ℚ) *
      ((catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ)) =
      ((i + j + 1 : ℕ) : ℚ) * ((i + j + 2 : ℕ) : ℚ) * ((i + j).choose j : ℚ) *
      ((catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ)) := by rw [hch_q]
  linarith

lemma eq_d10 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (h_alt : ∀ k, (M k : ℤ) = ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + i) * (k.choose i : ℤ) * (catalan (i + 1) : ℤ))
    (h_riordan : ∀ i j, ∑ k ∈ Finset.range p, (k.choose i : ℤ) * (k.choose j : ℤ) =
      ∑ l ∈ Finset.range (j + 1), ((i + l).choose j : ℤ) * (j.choose l : ℤ) * (p.choose (i + l + 1) : ℤ))
    (h_pfrac : ∀ i j, ∑ l ∈ Finset.range (j + 1),
      ((-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) =
      (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)))
    (hS_symm : ∀ i j, S i j = S j i)
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ)) :
    QEqMod p 2 (∑ k ∈ Finset.range p, (M k : ℚ) ^ 2)
      (2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
       2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) := by
  have hp : p.Prime := Fact.out
  -- Step 1: d-1 in ℚ
  have hd1 : (∑ k ∈ Finset.range p, (M k : ℚ) ^ 2) =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
        (-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) *
          (∑ k ∈ Finset.range p, (k.choose i : ℚ) * (k.choose j : ℚ)) := by
    have hM_ext : ∀ k < p, (M k : ℚ) =
        ∑ i ∈ Finset.range p, (-1 : ℚ) ^ (k + i) * (k.choose i : ℚ) * (catalan (i + 1) : ℚ) := by
      intro k hk
      have h1 : (M k : ℚ) =
          ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k + i) * (k.choose i : ℚ) * (catalan (i + 1) : ℚ) := by
        exact_mod_cast h_alt k
      rw [h1]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hnot
      rw [Finset.mem_range] at hnot
      simp [Nat.choose_eq_zero_of_lt (by omega : k < i)]
    calc ∑ k ∈ Finset.range p, (M k : ℚ) ^ 2
        = ∑ k ∈ Finset.range p, (M k : ℚ) * (M k : ℚ) := by simp [sq]
      _ = ∑ k ∈ Finset.range p,
            (∑ i ∈ Finset.range p, (-1 : ℚ) ^ (k + i) * (k.choose i : ℚ) * (catalan (i + 1) : ℚ)) *
            (∑ j ∈ Finset.range p, (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (catalan (j + 1) : ℚ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [hM_ext k hk]
      _ = ∑ k ∈ Finset.range p, ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
            (-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) *
              ((k.choose i : ℚ) * (k.choose j : ℚ)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hpow : (-1 : ℚ) ^ (k + i) * (-1 : ℚ) ^ (k + j) = (-1 : ℚ) ^ (i + j) := by
            rw [← pow_add]
            have : k + i + (k + j) = 2 * k + (i + j) := by omega
            rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
          calc (-1 : ℚ) ^ (k + i) * (k.choose i : ℚ) * (catalan (i + 1) : ℚ) *
                ((-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (catalan (j + 1) : ℚ))
              = ((-1 : ℚ) ^ (k + i) * (-1 : ℚ) ^ (k + j)) * (catalan (i + 1) : ℚ) *
                (catalan (j + 1) : ℚ) * ((k.choose i : ℚ) * (k.choose j : ℚ)) := by ring
            _ = _ := by rw [hpow]
      _ = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
            (-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) *
              (∑ k ∈ Finset.range p, (k.choose i : ℚ) * (k.choose j : ℚ)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
  -- Step 2: apply dnew_1 inside the double sum -> d-6
  have hd6 : QEqMod p 2 (∑ k ∈ Finset.range p, (M k : ℚ) ^ 2)
      ((p : ℚ) * ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
        (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ))) := by
    rw [hd1, Finset.mul_sum]
    apply QEqMod.sum hp
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum]
    apply QEqMod.sum hp
    intro j hj
    rw [Finset.mem_range] at hj
    have hd := dnew_1 (p := p) (i := i) (j := j) hp3 (h_riordan i j) (h_pfrac i j) (by omega) (by omega)
    have hcoeff_pint : PInt p ((-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ)) := by
      have : (-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) =
          (((-1 : ℤ) ^ (i + j) * (catalan (i + 1) : ℤ) * (catalan (j + 1) : ℤ) : ℤ) : ℚ) := by
        push_cast; ring
      rw [this]; exact PInt.int hp _
    have hm := hd.mul_left hp hcoeff_pint
    have hsimp : (-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) *
        ((p : ℚ) * (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ))) =
        (p : ℚ) * ((catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) /
          (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ))) := by
      have hsq : (-1 : ℚ) ^ (i + j) * (-1 : ℚ) ^ (i + j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℚ) ^ (i + j) * (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) *
            ((p : ℚ) * (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)))
          = ((-1 : ℚ) ^ (i + j) * (-1 : ℚ) ^ (i + j)) * (p : ℚ) *
            ((catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ))) := by ring
        _ = _ := by rw [hsq, one_mul]
    rwa [hsimp] at hm
  -- Step 3: Exact algebraic rewrite d-9 + reindex + symmetry + partial fractions -> d-10
  have h_alg : (p : ℚ) * ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
        (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) =
      2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
      2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
    have hstep1 : ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
          (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) =
        ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          ((i : ℚ) + (j : ℚ)) * (S i j : ℚ) /
            ((i : ℚ) * (j : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
      have hbij : ∀ (f : ℕ → ℚ), ∑ i ∈ Finset.range p, f (i + 1) = ∑ i ∈ Finset.Icc 1 p, f i := by
        intro f
        apply Finset.sum_nbij' (fun i => i + 1) (fun i => i - 1)
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
        · intro i _; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi; omega
        · intro i _; rfl
      have hrew : ∀ i j,
          (catalan (i + 1) : ℚ) * (catalan (j + 1) : ℚ) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)) =
          (((i + 1 : ℕ) : ℚ) + ((j + 1 : ℕ) : ℚ)) * (S (i + 1) (j + 1) : ℚ) /
            (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((i + 1 + 1 : ℕ) : ℚ) * ((j + 1 + 1 : ℕ) : ℚ)) := by
        intro i j
        rw [eq_d9 i j (hS_mul (i + 1) (j + 1))]
        push_cast; ring
      simp_rw [hrew]
      rw [hbij (fun i => ∑ j ∈ Finset.range p, ((i : ℚ) + ((j + 1 : ℕ) : ℚ)) * (S i (j + 1) : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 + 1 : ℕ) : ℚ)))]
      apply Finset.sum_congr rfl
      intro i _
      exact hbij (fun j => ((i : ℚ) + (j : ℚ)) * (S i j : ℚ) / ((i : ℚ) * (j : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)))
    rw [hstep1]
    have hsplit : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          ((i : ℚ) + (j : ℚ)) * (S i j : ℚ) /
            ((i : ℚ) * (j : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i j : ℚ) / ((j : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) +
        (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i j : ℚ) / ((i : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hi hj
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    have hsym_sum : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i j : ℚ) / ((j : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i j : ℚ) / ((i : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hS_symm j i]
      ring
    have hpfrac_sum : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i j : ℚ) / ((i : ℚ) * ((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ))) -
        (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hi hj
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hsplit, hsym_sum, hpfrac_sum]
    ring
  rwa [h_alg] at hd6

lemma eq_d11 (p : ℕ) (hp1 : 1 ≤ p)
    (hS_symm : ∀ i j, S i j = S j i)
    (hS_rec : ∀ i j, 4 * S i j = S (i + 1) j + S i (j + 1)) :
    2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
      (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
    (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
      (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) +
    (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) -
    (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ) := by
  have hstep1 : 2 * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
      ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S (i + 1) j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
    have h4 : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (4 * (S i j : ℚ)) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S (i + 1) j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) +
        (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i (j + 1) : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      have hr : (4 : ℚ) * (S i j : ℚ) = (S (i + 1) j : ℚ) + (S i (j + 1) : ℚ) := by
        exact_mod_cast hS_rec i j
      rw [hr, add_div]
    have hsym : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i (j + 1) : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S (i + 1) j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hS_symm j (i + 1)]
      ring
    have h4l : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (4 * (S i j : ℚ)) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
        4 * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
          (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    linarith
  have hshift : ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S (i + 1) j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
      (∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ))) +
      (∑ j ∈ Finset.Icc 1 p, (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) -
      (∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
    have h1 : ∑ i ∈ Finset.Icc 1 p, (∑ j ∈ Finset.Icc 1 p, (S (i + 1) j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) =
        ∑ i ∈ Finset.Icc 2 (p + 1), (∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ))) := by
      apply Finset.sum_nbij' (fun i => i + 1) (fun i => i - 1)
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i _; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi; omega
      · intro i _; rfl
    rw [h1]
    have hsplit1 : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 (p + 1) = insert 1 (Finset.Icc 2 (p + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum1 := Finset.sum_insert (f := fun i => ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)))
      (show p + 1 ∉ Finset.Icc 1 p by simp)
    have hsum2 := Finset.sum_insert (f := fun i => ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)))
      (show 1 ∉ Finset.Icc 2 (p + 1) by simp)
    rw [← hsplit1] at hsum1
    rw [← hsplit2] at hsum2
    have h1simp : (∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / (((1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) =
        ∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ) := by simp
    linarith
  have hm : 2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
      (p : ℚ) * (2 * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) := by ring
  rw [hm, hstep1, hshift]
  ring

lemma eq_d12 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ))
    (hbab : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2])
    (hb18 : ∑ k ∈ Finset.range (p - 1), (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) :
    QEqMod p 2
      ((p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)))
      (12 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) - 2 - 2 * (p : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hsplit : Finset.Icc 1 p = insert p (insert (p - 1) (Finset.Icc 1 (p - 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have hdist : (p : ℚ) * ((S (p + 1) p : ℚ) / (((p + 1 : ℕ) : ℚ) * ((p + 1 : ℕ) : ℚ)) +
      ((S (p + 1) (p - 1) : ℚ) / (((p + 1 : ℕ) : ℚ) * (((p - 1) + 1 : ℕ) : ℚ)) +
       ∑ j ∈ Finset.Icc 1 (p - 2), (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)))) =
      (p : ℚ) * (S (p + 1) p : ℚ) / (((p + 1 : ℕ) : ℚ) * ((p + 1 : ℕ) : ℚ)) +
      (p : ℚ) * (S (p + 1) (p - 1) : ℚ) / (((p + 1 : ℕ) : ℚ) * (((p - 1) + 1 : ℕ) : ℚ)) +
      (p : ℚ) * ∑ j ∈ Finset.Icc 1 (p - 2), (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
    ring
  rw [hdist]
  have h2p2 : (p + 1) * (2 * (p + 1)).choose (p + 1) = 2 * (2 * p + 1) * (2 * p).choose p := by
    have h1 := Nat.add_one_mul_choose_eq (2 * p + 1) p
    have h2 := Nat.choose_succ_right_eq (2 * p + 1) p
    have h3 : (2 * p + 1).choose (p + 1) = (2 * p + 1).choose p := by
      rw [← Nat.choose_symm (show p + 1 ≤ 2 * p + 1 by omega)]; congr 1; omega
    have h4 := Nat.add_one_mul_choose_eq (2 * p) p
    have h5 : 2 * (p + 1) = 2 * p + 1 + 1 := by omega
    rw [h5]
    calc (p + 1) * (2 * p + 1 + 1).choose (p + 1)
        = (2 * p + 1 + 1) * (2 * p + 1).choose p := by linarith
      _ = 2 * ((p + 1) * (2 * p + 1).choose (p + 1)) := by rw [h3]; ring
      _ = 2 * ((2 * p + 1) * (2 * p).choose p) := by linarith
      _ = 2 * (2 * p + 1) * (2 * p).choose p := by ring
  have h2p2_q : ((2 * (p + 1)).choose (p + 1) : ℚ) =
      2 * ((2 * p + 1 : ℕ) : ℚ) / ((p + 1 : ℕ) : ℚ) * ((2 * p).choose p : ℚ) := by
    have hne : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hq : ((p + 1 : ℕ) : ℚ) * ((2 * (p + 1)).choose (p + 1) : ℚ) =
        2 * ((2 * p + 1 : ℕ) : ℚ) * ((2 * p).choose p : ℚ) := by exact_mod_cast h2p2
    field_simp; linarith
  have hnot_p1 : ¬ p ∣ (p + 1) := by
    intro hd
    have := (Nat.dvd_add_right (dvd_refl p)).mp hd
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hbab_p : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
    have hmod := hbab.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
  -- Term 1: j = p gives 4 * p [mod p^2]
  have hterm_p : QEqMod p 2
      ((p : ℚ) * (S (p + 1) p : ℚ) / (((p + 1 : ℕ) : ℚ) * ((p + 1 : ℕ) : ℚ))) (4 * (p : ℚ)) := by
    have hSp : (S (p + 1) p : ℚ) = 2 * ((2 * p).choose p : ℚ) := by
      rw [S_rat_eq (hS_mul (p + 1) p), h2p2_q]
      have hch : (p + 1) * ((p + 1) + p).choose (p + 1) = (2 * p + 1) * (2 * p).choose p := by
        have h1 := Nat.add_one_mul_choose_eq (2 * p) p
        have h2 : (p + 1) + p = 2 * p + 1 := by omega
        rw [h2]; linarith
      have hch_q : ((p + 1 : ℕ) : ℚ) * (((p + 1) + p).choose (p + 1) : ℚ) =
          ((2 * p + 1 : ℕ) : ℚ) * ((2 * p).choose p : ℚ) := by exact_mod_cast hch
      have hne1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (((p + 1) + p).choose (p + 1) : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show p + 1 ≤ (p + 1) + p by omega); positivity
      have hne3 : ((2 * p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
      linear_combination ((2 * p).choose p : ℚ) * hch_q.symm
    rw [hSp]
    have hrew : (p : ℚ) * (2 * ((2 * p).choose p : ℚ)) / (((p + 1 : ℕ) : ℚ) * ((p + 1 : ℕ) : ℚ)) =
        (p : ℚ) * ((2 * ((2 * p).choose p : ℚ)) / (((p + 1) * (p + 1) : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hrew]
    have hrew2 : 4 * (p : ℚ) = (p : ℚ) * (4 : ℚ) := by ring
    rw [hrew2]
    apply QEqMod.mul_p
    have hv1 : PIntVal p ((2 * ((2 * p).choose p : ℚ)) / (((p + 1) * (p + 1) : ℕ) : ℚ)) 4 := by
      have h := PIntVal.div_nat (p := p) (2 * ((2 * p).choose p : ℤ)) (hp.not_dvd_mul hnot_p1 hnot_p1)
      push_cast at h
      rw [hbab_p] at h
      simpa [show (2 : ZMod p) * 2 = 4 by norm_num] using h
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) 4)
  -- Term 2: j = p - 1 gives -2 - 6*p [mod p^2]
  have hterm_pm1 : QEqMod p 2
      ((p : ℚ) * (S (p + 1) (p - 1) : ℚ) / (((p + 1 : ℕ) : ℚ) * (((p - 1) + 1 : ℕ) : ℚ)))
      (-2 - 6 * (p : ℚ)) := by
    have hSpm1 : (p : ℚ) * (S (p + 1) (p - 1) : ℚ) / (((p + 1 : ℕ) : ℚ) * (((p - 1) + 1 : ℕ) : ℚ)) =
        ((2 * p + 1 : ℕ) : ℚ) * ((2 * p).choose p : ℚ) / (((p + 1) * (2 * p - 1) : ℕ) : ℚ) := by
      rw [S_rat_eq (hS_mul (p + 1) (p - 1)), h2p2_q]
      have h2pm2 : 2 * (2 * p - 1) * (2 * (p - 1)).choose (p - 1) = p * (2 * p).choose p := by
        have h1 := Nat.add_one_mul_choose_eq (2 * p - 2) (p - 1)
        have h2 := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
        have h3 : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
          rw [← Nat.choose_symm (show p ≤ 2 * p - 1 by omega)]; congr 1; omega
        have ha : 2 * p - 2 + 1 = 2 * p - 1 := by omega
        have hb : 2 * p - 1 + 1 = 2 * p := by omega
        have hc : p - 1 + 1 = p := by omega
        have hd : 2 * (p - 1) = 2 * p - 2 := by omega
        rw [ha, hc, h3] at h1
        rw [hb, hc] at h2
        rw [hd]
        -- h1: (2p-1)*C(2p-2,p-1) = p*C(2p-1,p-1)
        -- h2: 2p*C(2p-1,p-1) = p*C(2p,p) => 2*C(2p-1,p-1) = C(2p,p)
        have h2' : 2 * (2 * p - 1).choose (p - 1) = (2 * p).choose p := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega); linarith
        linarith
      have hch_2p : (p + 1) * ((p + 1) + (p - 1)).choose (p + 1) = p * (2 * p).choose p := by
        have h1 : (p + 1) + (p - 1) = 2 * p := by omega
        rw [h1]
        have h2 := Nat.choose_succ_right_eq (2 * p) p
        have h3 : 2 * p - p = p := by omega
        rw [h3] at h2
        linarith
      have h2pm2_q : 2 * ((2 * p - 1 : ℕ) : ℚ) * ((2 * (p - 1)).choose (p - 1) : ℚ) =
          (p : ℚ) * ((2 * p).choose p : ℚ) := by exact_mod_cast h2pm2
      have hch_2p_q : ((p + 1 : ℕ) : ℚ) * (((p + 1) + (p - 1)).choose (p + 1) : ℚ) =
          (p : ℚ) * ((2 * p).choose p : ℚ) := by exact_mod_cast hch_2p
      have hp_eq : p - 1 + 1 = p := by omega
      rw [hp_eq]
      have hne_p : (p : ℚ) ≠ 0 := by positivity
      have hne_p1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne_2pm1 : ((2 * p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne_ch : (((p + 1) + (p - 1)).choose (p + 1) : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show p + 1 ≤ (p + 1) + (p - 1) by omega); positivity
      have hne_cb : ((2 * p).choose p : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show p ≤ 2 * p by omega); positivity
      rw [Nat.cast_mul]
      field_simp
      linear_combination h2pm2_q - hch_2p_q
    rw [hSpm1]
    have hnot_2pm1 : ¬ p ∣ (2 * p - 1) := by
      intro hd
      have h1 : p ∣ (2 * p - 1) + 1 := by
        have : 2 * p - 1 + 1 = 2 * p := by omega
        rw [this]; exact dvd_mul_left p 2
      have h2 := (Nat.dvd_add_right hd).mp h1
      have := Nat.le_of_dvd (by norm_num) h2; omega
    have hnot_den : ¬ p ∣ (p + 1) * (2 * p - 1) := hp.not_dvd_mul hnot_p1 hnot_2pm1
    have hden_q : QEqMod p 2 (((p + 1) * (2 * p - 1) : ℕ) : ℚ) (-1 + (p : ℚ) * 1) := by
      apply QEqMod.of_mul_p_sq (PInt.int hp 2)
      have hsub : ((2 * p - 1 : ℕ) : ℚ) = 2 * (p : ℚ) - 1 := by
        have : 1 ≤ 2 * p := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      push_cast; rw [hsub]; ring
    have hinv := qeq2_inv_of_neg_one_add_mul_p hp hnot_den (PInt.int hp 1) hden_q
    have hnum : QEqMod p 2 (((2 * p + 1 : ℕ) : ℚ) * ((2 * p).choose p : ℚ)) (2 + 4 * (p : ℚ)) := by
      have hm := (QEqMod.of_int_modEq hp hbab).mul_left hp (PInt.nat hp (2 * p + 1))
      push_cast at hm ⊢
      have hrew : (2 * (p : ℚ) + 1) * 2 = 2 + 4 * (p : ℚ) := by ring
      rwa [hrew] at hm
    have hmul := hnum.mul hp (PInt.mul hp (PInt.nat hp _) (PInt.nat hp _))
      ((PInt.int hp (-1)).sub hp ((PInt.nat hp p).mul hp (PInt.int hp 1))) hinv
    have hdrop : QEqMod p 2 ((2 + 4 * (p : ℚ)) * (-1 - (p : ℚ) * 1)) (-2 - 6 * (p : ℚ)) := by
      apply QEqMod.of_mul_p_sq (PInt.int hp (-4))
      ring
    simpa [div_eq_mul_inv] using hmul.trans hp hdrop
  -- Term 3: sum over j ∈ Icc 1 (p - 2) gives 12 * p * chi [mod p^2]
  have hterm_main : QEqMod p 2
      ((p : ℚ) * ∑ j ∈ Finset.Icc 1 (p - 2), (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)))
      (12 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ)) := by
    have hrew : 12 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) =
        (p : ℚ) * (12 * (jacobiSym (p : ℤ) 3 : ℚ)) := by ring
    rw [hrew]
    apply QEqMod.mul_p
    have hv1 : PIntVal p
        (∑ j ∈ Finset.Icc 1 (p - 2), (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)))
        (∑ j ∈ Finset.Icc 1 (p - 2), 4 * (((2 * j).choose j : ZMod p) / (((j + 1 : ℕ) : ZMod p) ^ 2))) := by
      apply PIntVal.sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hnot_j1 : ¬ p ∣ (j + 1) := not_dvd_of_lt (by omega) (by omega)
      have hnot_ch : ¬ p ∣ (p + 1 + j).choose j := choose_p_add_one_add_not_dvd hp3 hj.2
      have hrew_term : (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
          ((2 * (2 * p + 1) * (2 * p).choose p * (2 * j).choose j : ℤ) : ℚ) /
            (((p + 1) * (p + 1) * (j + 1) * (p + 1 + j).choose j : ℕ) : ℚ) := by
        rw [S_rat_eq (hS_mul (p + 1) j), h2p2_q]
        have hsym : ((p + 1) + j).choose (p + 1) = (p + 1 + j).choose j := by
          rw [← Nat.choose_symm (show p + 1 ≤ p + 1 + j by omega)]; congr 1; omega
        rw [hsym]
        have h1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h3 : (((p + 1 + j).choose j : ℕ) : ℚ) ≠ 0 := by
          have := Nat.choose_pos (show j ≤ p + 1 + j by omega); positivity
        push_cast; field_simp
      rw [hrew_term]
      have hnot_d : ¬ p ∣ (p + 1) * (p + 1) * (j + 1) * (p + 1 + j).choose j :=
        hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul hnot_p1 hnot_p1) hnot_j1) hnot_ch
      have hv := PIntVal.div_nat (p := p)
        (2 * (2 * p + 1) * (2 * p).choose p * (2 * j).choose j : ℤ) hnot_d
      have hzeq : ((2 * (2 * p + 1) * (2 * p).choose p * (2 * j).choose j : ℤ) : ZMod p) /
          (((p + 1) * (p + 1) * (j + 1) * (p + 1 + j).choose j : ℕ) : ZMod p) =
          4 * (((2 * j).choose j : ZMod p) / (((j + 1 : ℕ) : ZMod p) ^ 2)) := by
        push_cast
        rw [hbab_p, choose_p_add_one_add_mod_p hj.2]
        have hj1ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero hnot_j1
        push_cast
        simp only [ZMod.natCast_self, mul_zero, zero_add, mul_one, one_mul]
        field_simp
        ring
      rwa [hzeq] at hv
    have hsum_z : ∑ j ∈ Finset.Icc 1 (p - 2),
          4 * (((2 * j).choose j : ZMod p) / (((j + 1 : ℕ) : ZMod p) ^ 2)) =
        12 * (jacobiSym (p : ℤ) 3 : ZMod p) := by
      rw [← Finset.mul_sum]
      have hr : Finset.range (p - 1) = insert 0 (Finset.Icc 1 (p - 2)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)] at hb18
      simp at hb18
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination 4 * hb18
    rw [hsum_z] at hv1
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) (12 * jacobiSym (p : ℤ) 3))
  have hall := (hterm_p.add hp hterm_pm1).add hp hterm_main
  have hring : 4 * (p : ℚ) + (-2 - 6 * (p : ℚ)) + 12 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) =
      12 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) - 2 - 2 * (p : ℚ) := by ring
  rwa [hring] at hall

lemma eq_d13 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ))
    (hbab : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2])
    (hbab1 : ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2])
    (hb18 : ∑ k ∈ Finset.range (p - 1), (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1) :
    QEqMod p 2
      ((p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ))
      (6 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) - 2) := by
  have hp : p.Prime := Fact.out
  have hS1 : ∀ j, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ) =
      2 * ((2 * j).choose j : ℚ) / (((j + 1 : ℕ) : ℚ) ^ 2) := by
    intro j
    rw [S_rat_eq (hS_mul 1 j)]
    have hch : (1 + j).choose 1 = j + 1 := by rw [Nat.choose_one_right]; omega
    rw [hch]
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    norm_num
    field_simp
  simp_rw [hS1]
  have hsplit : Finset.Icc 1 p = insert p (insert (p - 1) (Finset.Icc 1 (p - 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have hdist : (p : ℚ) * (2 * ((2 * p).choose p : ℚ) / (((p + 1 : ℕ) : ℚ) ^ 2) +
      (2 * ((2 * (p - 1)).choose (p - 1) : ℚ) / (((p - 1 + 1 : ℕ) : ℚ) ^ 2) +
       ∑ j ∈ Finset.Icc 1 (p - 2), 2 * ((2 * j).choose j : ℚ) / (((j + 1 : ℕ) : ℚ) ^ 2))) =
      (p : ℚ) * (2 * ((2 * p).choose p : ℚ) / (((p + 1 : ℕ) : ℚ) ^ 2)) +
      (p : ℚ) * (2 * ((2 * (p - 1)).choose (p - 1) : ℚ) / (((p - 1 + 1 : ℕ) : ℚ) ^ 2)) +
      (p : ℚ) * ∑ j ∈ Finset.Icc 1 (p - 2), 2 * ((2 * j).choose j : ℚ) / (((j + 1 : ℕ) : ℚ) ^ 2) := by
    ring
  rw [hdist]
  have hnot_p1 : ¬ p ∣ (p + 1) := by
    intro hd
    have := (Nat.dvd_add_right (dvd_refl p)).mp hd
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hbab_p : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
    have hmod := hbab.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
  -- Term 1: j = p gives 4 * p [mod p^2]
  have hterm_p : QEqMod p 2 ((p : ℚ) * (2 * ((2 * p).choose p : ℚ) / (((p + 1 : ℕ) : ℚ) ^ 2))) (4 * (p : ℚ)) := by
    have hrew : 4 * (p : ℚ) = (p : ℚ) * (4 : ℚ) := by ring
    rw [hrew]
    apply QEqMod.mul_p
    have hv1 : PIntVal p (2 * ((2 * p).choose p : ℚ) / (((p + 1 : ℕ) : ℚ) ^ 2)) 4 := by
      have h := PIntVal.div_nat (p := p) (2 * ((2 * p).choose p : ℤ)) (hp.not_dvd_mul hnot_p1 hnot_p1)
      have hq : ((2 * ((2 * p).choose p : ℤ) : ℤ) : ℚ) / (((p + 1) * (p + 1) : ℕ) : ℚ) =
          2 * ((2 * p).choose p : ℚ) / (((p + 1 : ℕ) : ℚ) ^ 2) := by push_cast; ring
      rw [hq] at h
      push_cast at h
      rw [hbab_p] at h
      simpa [show (2 : ZMod p) * 2 = 4 by norm_num] using h
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) 4)
  -- Term 2: j = p - 1 gives -2 - 4*p [mod p^2]
  have hterm_pm1 : QEqMod p 2
      ((p : ℚ) * (2 * ((2 * (p - 1)).choose (p - 1) : ℚ) / (((p - 1 + 1 : ℕ) : ℚ) ^ 2)))
      (-2 - 4 * (p : ℚ)) := by
    have h2pm1 : (2 * p - 1) * (2 * (p - 1)).choose (p - 1) = p * (2 * p - 1).choose (p - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * p - 2) (p - 1)
      have h3 : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
        rw [← Nat.choose_symm (show p ≤ 2 * p - 1 by omega)]; congr 1; omega
      have ha : 2 * p - 2 + 1 = 2 * p - 1 := by omega
      have hc : p - 1 + 1 = p := by omega
      have hd : 2 * (p - 1) = 2 * p - 2 := by omega
      rw [ha, hc, h3] at h1
      rw [hd]; linarith
    have hrew : (p : ℚ) * (2 * ((2 * (p - 1)).choose (p - 1) : ℚ) / (((p - 1 + 1 : ℕ) : ℚ) ^ 2)) =
        (2 * ((2 * p - 1).choose (p - 1) : ℚ)) * (1 / ((2 * p - 1 : ℕ) : ℚ)) := by
      have hp_eq : p - 1 + 1 = p := by omega
      rw [hp_eq]
      have hne_p : (p : ℚ) ≠ 0 := by positivity
      have hne_2pm1 : ((2 * p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq : ((2 * p - 1 : ℕ) : ℚ) * ((2 * (p - 1)).choose (p - 1) : ℚ) =
          (p : ℚ) * ((2 * p - 1).choose (p - 1) : ℚ) := by exact_mod_cast h2pm1
      field_simp
      linarith
    rw [hrew]
    have hnot_2pm1 : ¬ p ∣ (2 * p - 1) := by
      intro hd
      have h1 : p ∣ (2 * p - 1) + 1 := by
        have : 2 * p - 1 + 1 = 2 * p := by omega
        rw [this]; exact dvd_mul_left p 2
      have h2 := (Nat.dvd_add_right hd).mp h1
      have := Nat.le_of_dvd (by norm_num) h2; omega
    have hden_q : QEqMod p 2 ((2 * p - 1 : ℕ) : ℚ) (-1 + (p : ℚ) * 2) := by
      apply QEqMod.of_eq hp
      have : 1 ≤ 2 * p := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hinv := qeq2_inv_of_neg_one_add_mul_p hp hnot_2pm1 (PInt.int hp 2) hden_q
    have hnum : QEqMod p 2 (2 * ((2 * p - 1).choose (p - 1) : ℚ)) 2 := by
      simpa using (QEqMod.of_int_modEq hp hbab1).mul_left hp (PInt.int hp 2)
    have hm := hnum.mul hp (PInt.mul hp (PInt.int hp 2) (PInt.nat hp _))
      ((PInt.int hp (-1)).sub hp ((PInt.nat hp p).mul hp (PInt.int hp 2))) hinv
    push_cast at hm
    have hrew2 : (2 : ℚ) * (-1 - (p : ℚ) * 2) = -2 - 4 * (p : ℚ) := by ring
    rwa [hrew2] at hm
  -- Term 3: sum over j ∈ Icc 1 (p - 2) gives 6 * p * chi [mod p^2]
  have hterm_main : QEqMod p 2
      ((p : ℚ) * ∑ j ∈ Finset.Icc 1 (p - 2), 2 * ((2 * j).choose j : ℚ) / (((j + 1 : ℕ) : ℚ) ^ 2))
      (6 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ)) := by
    have hrew : 6 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) =
        (p : ℚ) * (6 * (jacobiSym (p : ℤ) 3 : ℚ)) := by ring
    rw [hrew]
    apply QEqMod.mul_p
    have hv1 : PIntVal p
        (∑ j ∈ Finset.Icc 1 (p - 2), 2 * ((2 * j).choose j : ℚ) / (((j + 1 : ℕ) : ℚ) ^ 2))
        (∑ j ∈ Finset.Icc 1 (p - 2), 2 * (((2 * j).choose j : ZMod p) / (((j + 1 : ℕ) : ZMod p) ^ 2))) := by
      apply PIntVal.sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hnot_j1 : ¬ p ∣ (j + 1) := not_dvd_of_lt (by omega) (by omega)
      have h := PIntVal.div_nat (p := p) (2 * ((2 * j).choose j : ℤ)) (hp.not_dvd_mul hnot_j1 hnot_j1)
      have hq : ((2 * ((2 * j).choose j : ℤ) : ℤ) : ℚ) / (((j + 1) * (j + 1) : ℕ) : ℚ) =
          2 * ((2 * j).choose j : ℚ) / (((j + 1 : ℕ) : ℚ) ^ 2) := by push_cast; ring
      have hz : ((2 * ((2 * j).choose j : ℤ) : ℤ) : ZMod p) / (((j + 1) * (j + 1) : ℕ) : ZMod p) =
          2 * (((2 * j).choose j : ZMod p) / (((j + 1 : ℕ) : ZMod p) ^ 2)) := by push_cast; ring
      rwa [hq, hz] at h
    have hsum_z : ∑ j ∈ Finset.Icc 1 (p - 2),
          2 * (((2 * j).choose j : ZMod p) / (((j + 1 : ℕ) : ZMod p) ^ 2)) =
        6 * (jacobiSym (p : ℤ) 3 : ZMod p) := by
      rw [← Finset.mul_sum]
      have hr : Finset.range (p - 1) = insert 0 (Finset.Icc 1 (p - 2)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)] at hb18
      simp at hb18
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination 2 * hb18
    rw [hsum_z] at hv1
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) (6 * jacobiSym (p : ℤ) 3))
  have hall := (hterm_p.add hp hterm_pm1).add hp hterm_main
  have hring : 4 * (p : ℚ) + (-2 - 4 * (p : ℚ)) + 6 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) =
      6 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) - 2 := by ring
  rwa [hring] at hall

lemma eq_d16 (p : ℕ) (hp3 : 3 < p) :
    (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
      (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) =
    (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
      (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) +
    (∑ j ∈ Finset.Icc 1 p, (S p j : ℚ) / ((j + 1 : ℕ) : ℚ)) +
    (∑ i ∈ Finset.Icc 1 (p - 1), (S i (p - 1) : ℚ) / (i : ℚ)) +
    (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), (S i p : ℚ) / ((i : ℚ) * ((p + 1 : ℕ) : ℚ)) := by
  have hpne : (p : ℚ) ≠ 0 := by positivity
  have hsplit_i : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_i := Finset.sum_insert
    (f := fun i => ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)))
    (show p ∉ Finset.Icc 1 (p - 1) by simp; omega)
  rw [← hsplit_i] at hsum_i
  rw [hsum_i]
  have hsplit_j : Finset.Icc 1 p = insert p (insert (p - 1) (Finset.Icc 1 (p - 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hinner : ∀ i ∈ Finset.Icc 1 (p - 1),
      ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) =
      (S i p : ℚ) / ((i : ℚ) * ((p + 1 : ℕ) : ℚ)) +
      (S i (p - 1) : ℚ) / ((i : ℚ) * (p : ℚ)) +
      ∑ j ∈ Finset.Icc 1 (p - 2), (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
    intro i _
    rw [hsplit_j, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have hpe : p - 1 + 1 = p := by omega
    rw [hpe]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpi : (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S p j : ℚ) / ((p : ℚ) * ((j + 1 : ℕ) : ℚ)) =
      ∑ j ∈ Finset.Icc 1 p, (S p j : ℚ) / ((j + 1 : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; field_simp
  have hpm1 : (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), (S i (p - 1) : ℚ) / ((i : ℚ) * (p : ℚ)) =
      ∑ i ∈ Finset.Icc 1 (p - 1), (S i (p - 1) : ℚ) / (i : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; field_simp
  linear_combination hpi + hpm1

lemma eq_d17 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ))
    (hbab : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2])
    (hbnew4 : ∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose i : ZMod p) / (i : ZMod p)) = 0) :
    QEqMod p 2
      ((p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), (S i p : ℚ) / ((i : ℚ) * ((p + 1 : ℕ) : ℚ))) 0 := by
  have hp : p.Prime := Fact.out
  have hnot_p1 : ¬ p ∣ (p + 1) := by
    intro hd
    have := (Nat.dvd_add_right (dvd_refl p)).mp hd
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hbab_p : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
    have hmod := hbab.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
  have hrew : (0 : ℚ) = (p : ℚ) * 0 := by ring
  rw [hrew]
  apply QEqMod.mul_p
  have hv : PIntVal p
      (∑ i ∈ Finset.Icc 1 (p - 1), (S i p : ℚ) / ((i : ℚ) * ((p + 1 : ℕ) : ℚ)))
      (∑ i ∈ Finset.Icc 1 (p - 1), 2 * (((2 * i).choose i : ZMod p) / (i : ZMod p))) := by
    apply PIntVal.sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hnot_i : ¬ p ∣ i := not_dvd_of_lt hi.1 (by omega)
    have hnot_ch : ¬ p ∣ (p + i).choose i := choose_p_add_not_dvd hp hi.2
    have hch_mod : (((p + i).choose i : ℕ) : ZMod p) = 1 := by
      have hq := (choose_p_add_mod_sq hp i hi.2).weaken_2_to_1
      have h1 : QEqMod p 1 (((p + i).choose i : ℕ) : ℚ) 1 := by
        have hdrop : QEqMod p 1 (1 + (p : ℚ) * Hq i) 1 := by
          rcases PInt_Hq hp (n := i) (by omega) with ⟨u, d, hd, hHq⟩
          refine ⟨u, d, hd, ?_⟩
          rw [hHq]; push_cast; ring
        exact hq.trans hp hdrop
      have hmod := h1.to_int_modEq hp (a := ((p + i).choose i : ℤ)) (b := 1)
      rw [pow_one] at hmod
      simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    have hSrew : (S i p : ℚ) / ((i : ℚ) * ((p + 1 : ℕ) : ℚ)) =
        (((2 * i).choose i * (2 * p).choose p : ℤ) : ℚ) /
          ((i * (p + 1) * (p + i).choose i : ℕ) : ℚ) := by
      rw [S_rat_eq (hS_mul i p), add_comm i p]
      have h1 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h3 : (((p + i).choose i : ℕ) : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show i ≤ p + i by omega); positivity
      push_cast; field_simp
    rw [hSrew]
    have hnot_d : ¬ p ∣ i * (p + 1) * (p + i).choose i :=
      hp.not_dvd_mul (hp.not_dvd_mul hnot_i hnot_p1) hnot_ch
    have hv1 := PIntVal.div_nat (p := p) ((2 * i).choose i * (2 * p).choose p : ℤ) hnot_d
    have hzeq : (((2 * i).choose i * (2 * p).choose p : ℤ) : ZMod p) /
        ((i * (p + 1) * (p + i).choose i : ℕ) : ZMod p) =
        2 * (((2 * i).choose i : ZMod p) / (i : ZMod p)) := by
      push_cast
      rw [hbab_p, hch_mod]
      simp only [ZMod.natCast_self, zero_add, mul_one]
      ring
    rwa [hzeq] at hv1
  rw [← Finset.mul_sum, hbnew4, mul_zero] at hv
  exact hv.qeq1 (by simpa using PIntVal.int (p := p) 0)

lemma eq_d18 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ))
    (hbab1 : ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2])
    (hb3 : ∑ k ∈ Finset.range p, ((2 * k).choose k : ℤ) ≡ jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2])
    (hbnew4 : ∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose i : ZMod p) / (i : ZMod p)) = 0)
    (hb8 : ∑ k ∈ Finset.range p, ((2 * k).choose k : ZMod p) * Hmod p k =
      -(jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p))
    (hqp3 : (p : ℤ) * qp p 3 = (3 : ℤ) ^ (p - 1) - 1) :
    QEqMod p 2
      (∑ i ∈ Finset.Icc 1 (p - 1), (S i (p - 1) : ℚ) / (i : ℚ))
      (2 * (p : ℚ) + 1 - (jacobiSym (p : ℤ) 3 : ℚ) * (2 * (p : ℚ) + (3 : ℚ) ^ (p - 1))) := by
  have hp : p.Prime := Fact.out
  have hnot_2pm1 : ¬ p ∣ (2 * p - 1) := by
    intro hd
    have h1 : p ∣ (2 * p - 1) + 1 := by
      have : 2 * p - 1 + 1 = 2 * p := by omega
      rw [this]; exact dvd_mul_left p 2
    have h2 := (Nat.dvd_add_right hd).mp h1
    have := Nat.le_of_dvd (by norm_num) h2; omega
  have hpref : QEqMod p 2 (((2 * p - 1).choose (p - 1) : ℚ) / ((2 * p - 1 : ℕ) : ℚ))
      (-(2 * (p : ℚ) + 1)) := by
    have hden_q : QEqMod p 2 ((2 * p - 1 : ℕ) : ℚ) (-1 + (p : ℚ) * 2) := by
      apply QEqMod.of_eq hp
      have : 1 ≤ 2 * p := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hinv := qeq2_inv_of_neg_one_add_mul_p hp hnot_2pm1 (PInt.int hp 2) hden_q
    have hm := (QEqMod.of_int_modEq hp hbab1).mul hp (PInt.nat hp _)
      ((PInt.int hp (-1)).sub hp ((PInt.nat hp p).mul hp (PInt.int hp 2))) hinv
    have hrew : (1 : ℚ) * (-1 - (p : ℚ) * 2) = -(2 * (p : ℚ) + 1) := by ring
    simpa [div_eq_mul_inv, hrew] using hm
  have hterm : ∀ i ∈ Finset.Icc 1 (p - 1),
      QEqMod p 2 ((S i (p - 1) : ℚ) / (i : ℚ))
        (-(2 * (p : ℚ) + 1) * ((2 * i).choose i : ℚ) +
         (p : ℚ) * ((2 * i).choose i : ℚ) * Hq (i - 1)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hSrew : (S i (p - 1) : ℚ) / (i : ℚ) =
        (((2 * p - 1).choose (p - 1) : ℚ) / ((2 * p - 1 : ℕ) : ℚ)) *
        (((2 * i).choose i : ℚ) * (1 / ((p + (i - 1)).choose (i - 1) : ℚ))) := by
      rw [S_rat_eq (hS_mul i (p - 1))]
      have h2pm1 : (2 * p - 1) * (2 * (p - 1)).choose (p - 1) = p * (2 * p - 1).choose (p - 1) := by
        have h1 := Nat.add_one_mul_choose_eq (2 * p - 2) (p - 1)
        have h3 : (2 * p - 1).choose p = (2 * p - 1).choose (p - 1) := by
          rw [← Nat.choose_symm (show p ≤ 2 * p - 1 by omega)]; congr 1; omega
        have ha : 2 * p - 2 + 1 = 2 * p - 1 := by omega
        have hc : p - 1 + 1 = p := by omega
        have hd : 2 * (p - 1) = 2 * p - 2 := by omega
        rw [ha, hc, h3] at h1; rw [hd]; linarith
      have hch_i : i * (i + (p - 1)).choose i = p * (p + (i - 1)).choose (i - 1) := by
        have h1 := Nat.choose_succ_right_eq (p + (i - 1)) (i - 1)
        have ha : i - 1 + 1 = i := by omega
        have hb : p + (i - 1) - (i - 1) = p := by omega
        have hc : p + (i - 1) = i + (p - 1) := by omega
        rw [ha, hb] at h1
        rw [← hc]
        linarith
      have h2pm1_q : ((2 * p - 1 : ℕ) : ℚ) * ((2 * (p - 1)).choose (p - 1) : ℚ) =
          (p : ℚ) * ((2 * p - 1).choose (p - 1) : ℚ) := by exact_mod_cast h2pm1
      have hch_i_q : (i : ℚ) * ((i + (p - 1)).choose i : ℚ) =
          (p : ℚ) * ((p + (i - 1)).choose (i - 1) : ℚ) := by exact_mod_cast hch_i
      have hne_i : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne_2pm1 : ((2 * p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne_c1 : ((i + (p - 1)).choose i : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show i ≤ i + (p - 1) by omega); positivity
      have hne_c2 : ((p + (i - 1)).choose (i - 1) : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show i - 1 ≤ p + (i - 1) by omega); positivity
      field_simp
      calc ((2 * i).choose i : ℚ) * ((2 * (p - 1)).choose (p - 1) : ℚ) *
            ((2 * p - 1 : ℕ) : ℚ) * ((p + (i - 1)).choose (i - 1) : ℚ)
          = ((2 * i).choose i : ℚ) * (((2 * p - 1 : ℕ) : ℚ) * ((2 * (p - 1)).choose (p - 1) : ℚ)) *
            ((p + (i - 1)).choose (i - 1) : ℚ) := by ring
        _ = ((2 * i).choose i : ℚ) * ((p : ℚ) * ((2 * p - 1).choose (p - 1) : ℚ)) *
            ((p + (i - 1)).choose (i - 1) : ℚ) := by rw [h2pm1_q]
        _ = ((2 * p - 1).choose (p - 1) : ℚ) * ((2 * i).choose i : ℚ) *
            ((p : ℚ) * ((p + (i - 1)).choose (i - 1) : ℚ)) := by ring
        _ = ((2 * p - 1).choose (p - 1) : ℚ) * ((2 * i).choose i : ℚ) *
            ((i : ℚ) * ((i + (p - 1)).choose i : ℚ)) := by rw [← hch_i_q]
        _ = _ := by ring
    rw [hSrew]
    have hnot_ch := choose_p_add_not_dvd hp (j := i - 1) (by omega)
    have hinv := qeq2_inv_of_one_add_mul_p hp hnot_ch (PInt_Hq hp (by omega))
      (choose_p_add_mod_sq hp (i - 1) (by omega))
    have hright := hinv.mul_left hp (PInt.nat hp ((2 * i).choose i))
    have hright_pint : PInt p (((2 * i).choose i : ℚ) * (1 - (p : ℚ) * Hq (i - 1))) :=
      (PInt.nat hp _).mul hp ((PInt.int hp 1).sub hp ((PInt.nat hp p).mul hp (PInt_Hq hp (by omega))))
    have hpref_pint : PInt p (((2 * p - 1).choose (p - 1) : ℚ) / ((2 * p - 1 : ℕ) : ℚ)) :=
      PInt.div_nat _ hnot_2pm1
    have hm := hpref.mul hp hpref_pint hright_pint hright
    have hdrop : QEqMod p 2 (-(2 * (p : ℚ) + 1) * (((2 * i).choose i : ℚ) * (1 - (p : ℚ) * Hq (i - 1))))
        (-(2 * (p : ℚ) + 1) * ((2 * i).choose i : ℚ) + (p : ℚ) * ((2 * i).choose i : ℚ) * Hq (i - 1)) := by
      apply QEqMod.of_mul_p_sq (((PInt.int hp 2).mul hp (PInt.nat hp ((2 * i).choose i))).mul hp (PInt_Hq hp (n := i - 1) (by omega)))
      ring
    exact hm.trans hp hdrop
  have hsum1 := QEqMod.sum hp (Finset.Icc 1 (p - 1)) _ _ hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  -- Evaluate the two sums:
  -- Sum A: -(2p+1) * sum_{i=1}^{p-1} C(2i, i) == -(2p+1) * (chi - 1) [mod p^2]
  have hsumA : QEqMod p 2
      (-(2 * (p : ℚ) + 1) * ∑ i ∈ Finset.Icc 1 (p - 1), ((2 * i).choose i : ℚ))
      (-(2 * (p : ℚ) + 1) * ((jacobiSym (p : ℤ) 3 : ℚ) - 1)) := by
    have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hcb1 : (∑ i ∈ Finset.Icc 1 (p - 1), ((2 * i).choose i : ℤ)) ≡ jacobiSym (p : ℤ) 3 - 1 [ZMOD (p : ℤ) ^ 2] := by
      rw [hr, Finset.sum_insert (by simp)] at hb3
      simp only [mul_zero, Nat.choose_self, Nat.cast_one] at hb3
      have := hb3.sub_right 1
      simpa using this
    have hq := QEqMod.of_int_modEq hp hcb1
    push_cast at hq
    exact hq.mul_left hp ((PInt.int hp 2).mul hp (PInt.nat hp p) |>.add hp (PInt.int hp 1) |>.neg)
  -- Sum B: p * sum_{i=1}^{p-1} C(2i,i) * Hq(i-1) == -p * chi * qp p 3 [mod p^2]
  have hsumB : QEqMod p 2
      (∑ i ∈ Finset.Icc 1 (p - 1), (p : ℚ) * ((2 * i).choose i : ℚ) * Hq (i - 1))
      (-(p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ)) := by
    have hfac : (∑ i ∈ Finset.Icc 1 (p - 1), (p : ℚ) * ((2 * i).choose i : ℚ) * Hq (i - 1)) =
        (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), ((2 * i).choose i : ℚ) * Hq (i - 1) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have hrhs : -(p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ) =
        (p : ℚ) * (-(jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ)) := by ring
    rw [hfac, hrhs]
    apply QEqMod.mul_p
    have hv1 : PIntVal p (∑ i ∈ Finset.Icc 1 (p - 1), ((2 * i).choose i : ℚ) * Hq (i - 1))
        (∑ i ∈ Finset.Icc 1 (p - 1), ((2 * i).choose i : ZMod p) * Hmod p (i - 1)) := by
      apply PIntVal.sum
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (PIntVal.nat (p := p) _).mul (PIntVal.hq (by omega))
    have hzeq : ∑ i ∈ Finset.Icc 1 (p - 1), ((2 * i).choose i : ZMod p) * Hmod p (i - 1) =
        -(jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p) := by
      have hsplitH : ∀ i ∈ Finset.Icc 1 (p - 1),
          ((2 * i).choose i : ZMod p) * Hmod p (i - 1) =
          ((2 * i).choose i : ZMod p) * Hmod p i - (((2 * i).choose i : ZMod p) / (i : ZMod p)) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hHi : Hmod p i = Hmod p (i - 1) + (i : ZMod p)⁻¹ := by
          unfold Hmod
          have hs : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp; omega)]
          ring
        rw [hHi, mul_add, div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl hsplitH, Finset.sum_sub_distrib, hbnew4, sub_zero]
      have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)] at hb8
      have hH0 : Hmod p 0 = 0 := by simp [Hmod]
      rw [hH0, mul_zero, zero_add] at hb8
      exact hb8
    rw [hzeq] at hv1
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) (-(jacobiSym (p : ℤ) 3) * qp p 3))
  have hall := hsum1.trans hp (hsumA.add hp hsumB)
  have hqp3_q : (p : ℚ) * (qp p 3 : ℚ) = (3 : ℚ) ^ (p - 1) - 1 := by exact_mod_cast hqp3
  have hring : -(2 * (p : ℚ) + 1) * ((jacobiSym (p : ℤ) 3 : ℚ) - 1) +
      -(p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ) =
      2 * (p : ℚ) + 1 - (jacobiSym (p : ℤ) 3 : ℚ) * (2 * (p : ℚ) + (3 : ℚ) ^ (p - 1)) := by
    linear_combination -(jacobiSym (p : ℤ) 3 : ℚ) * hqp3_q
  rwa [hring] at hall

lemma eq_d19 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ))
    (hbab : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2])
    (hcat : 2 * ∑ k ∈ Finset.range p, (catalan k : ℤ) ≡ 3 * jacobiSym (p : ℤ) 3 - 1 [ZMOD (p : ℤ) ^ 2])
    (hb9 : ∑ k ∈ Finset.range p, (catalan k : ZMod p) * Hmod p k =
      -(3 : ZMod p) / 2 * (jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p))
    (hqp3 : (p : ℤ) * qp p 3 = (3 : ℤ) ^ (p - 1) - 1) :
    QEqMod p 2
      (∑ j ∈ Finset.Icc 1 p, (S p j : ℚ) / ((j + 1 : ℕ) : ℚ))
      ((3 : ℚ) ^ p * (jacobiSym (p : ℤ) 3 : ℚ) - 2 * (p : ℚ) - 1) := by
  have hp : p.Prime := Fact.out
  have hnot_p1 : ¬ p ∣ (p + 1) := by
    intro hd
    have := (Nat.dvd_add_right (dvd_refl p)).mp hd
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hsplit : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  -- Term j = p: S(p,p)/(p+1) = C(2p,p)/(p+1) == 2 - 2*p [mod p^2]
  have hterm_p : QEqMod p 2 ((S p p : ℚ) / ((p + 1 : ℕ) : ℚ)) (2 - 2 * (p : ℚ)) := by
    have hSpp : (S p p : ℚ) = ((2 * p).choose p : ℚ) := by
      rw [S_rat_eq (hS_mul p p)]
      have h2p : p + p = 2 * p := by omega
      rw [h2p]
      have hne : ((2 * p).choose p : ℚ) ≠ 0 := by
        have := Nat.choose_pos (show p ≤ 2 * p by omega); positivity
      field_simp
    rw [hSpp]
    have hden_q : QEqMod p 2 ((p + 1 : ℕ) : ℚ) (1 + (p : ℚ) * 1) := by
      apply QEqMod.of_eq hp; push_cast; ring
    have hinv := qeq2_inv_of_one_add_mul_p hp hnot_p1 (PInt.int hp 1) hden_q
    have hm := (QEqMod.of_int_modEq hp hbab).mul hp (PInt.nat hp _)
      ((PInt.int hp 1).sub hp ((PInt.nat hp p).mul hp (PInt.int hp 1))) hinv
    push_cast at hm
    have hrew : (2 : ℚ) * (1 - (p : ℚ) * 1) = 2 - 2 * (p : ℚ) := by ring
    rw [hrew] at hm
    simpa [div_eq_mul_inv] using hm
  -- Terms 1 ≤ j ≤ p - 1: S(p, j)/(j+1) = C(2p,p) * catalan j / C(p+j, j) == 2 * catalan j * (1 - p * Hq j)
  have hterm_j : ∀ j ∈ Finset.Icc 1 (p - 1),
      QEqMod p 2 ((S p j : ℚ) / ((j + 1 : ℕ) : ℚ))
        (2 * (catalan j : ℚ) - 2 * (p : ℚ) * (catalan j : ℚ) * Hq j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hrew : (S p j : ℚ) / ((j + 1 : ℕ) : ℚ) =
        ((2 * p).choose p : ℚ) * ((catalan j : ℚ) * (1 / ((p + j).choose j : ℚ))) := by
      rw [S_rat_eq (hS_mul p j)]
      have hsc : ((j + 1 : ℕ) : ℚ) * (catalan j : ℚ) = ((2 * j).choose j : ℚ) := by
        exact_mod_cast succ_mul_catalan j
      have hsym : (p + j).choose p = (p + j).choose j := by
        rw [← Nat.choose_symm (show p ≤ p + j by omega)]; congr 1; omega
      rw [hsym, ← hsc]
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    rw [hrew]
    have hnot_ch := choose_p_add_not_dvd hp hj.2
    have hinv := qeq2_inv_of_one_add_mul_p hp hnot_ch (PInt_Hq hp (by omega))
      (choose_p_add_mod_sq hp j hj.2)
    have hright := hinv.mul_left hp (PInt.nat hp (catalan j))
    have hright_pint : PInt p ((catalan j : ℚ) * (1 - (p : ℚ) * Hq j)) :=
      (PInt.nat hp _).mul hp ((PInt.int hp 1).sub hp ((PInt.nat hp p).mul hp (PInt_Hq hp (by omega))))
    have hm := (QEqMod.of_int_modEq hp hbab).mul hp (PInt.nat hp _) hright_pint hright
    have hrew2 : ((2 : ℤ) : ℚ) * ((catalan j : ℚ) * (1 - (p : ℚ) * Hq j)) =
        2 * (catalan j : ℚ) - 2 * (p : ℚ) * (catalan j : ℚ) * Hq j := by push_cast; ring
    rwa [hrew2] at hm
  have hsum_j := QEqMod.sum hp (Finset.Icc 1 (p - 1)) _ _ hterm_j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_j
  have hsumA : QEqMod p 2 (2 * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℚ))
      (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 3) := by
    have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), catalan_zero] at hcat
    have hcat1 : 2 * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℤ) ≡ 3 * jacobiSym (p : ℤ) 3 - 3 [ZMOD (p : ℤ) ^ 2] := by
      have h1 := hcat.sub_right 2
      have hl : 2 * ((1 : ℤ) + ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℤ)) - 2 =
          2 * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℤ) := by ring
      have hr2 : 3 * jacobiSym (p : ℤ) 3 - 1 - 2 = 3 * jacobiSym (p : ℤ) 3 - 3 := by ring
      simpa [hl, hr2] using h1
    simpa using QEqMod.of_int_modEq hp hcat1
  have hsumB : QEqMod p 2
      (∑ j ∈ Finset.Icc 1 (p - 1), 2 * (p : ℚ) * (catalan j : ℚ) * Hq j)
      (-3 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ)) := by
    have hfac : (∑ j ∈ Finset.Icc 1 (p - 1), 2 * (p : ℚ) * (catalan j : ℚ) * Hq j) =
        (p : ℚ) * (2 * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℚ) * Hq j) := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hrhs : -3 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ) =
        (p : ℚ) * (-3 * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ)) := by ring
    rw [hfac, hrhs]
    apply QEqMod.mul_p
    have hv1 : PIntVal p (2 * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℚ) * Hq j)
        (2 * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ZMod p) * Hmod p j) := by
      have hsum_v : PIntVal p (∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ℚ) * Hq j)
          (∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ZMod p) * Hmod p j) := by
        apply PIntVal.sum
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact (PIntVal.nat (p := p) _).mul (PIntVal.hq (by omega))
      simpa using (PIntVal.int (p := p) 2).mul hsum_v
    have hzeq : (2 : ZMod p) * ∑ j ∈ Finset.Icc 1 (p - 1), (catalan j : ZMod p) * Hmod p j =
        -3 * (jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p) := by
      have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)] at hb9
      have hH0 : Hmod p 0 = 0 := by simp [Hmod]
      rw [hH0, mul_zero, zero_add] at hb9
      rw [hb9]
      have h2ne : (2 : ZMod p) ≠ 0 := p_not_dvd_zmod_ne_zero (not_dvd_of_lt (k := 2) (by omega) (by omega))
      field_simp
    rw [hzeq] at hv1
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) (-3 * jacobiSym (p : ℤ) 3 * qp p 3))
  have hall := hterm_p.add hp (hsum_j.trans hp (hsumA.sub hp hsumB))
  have hqp3_q : (p : ℚ) * (qp p 3 : ℚ) = (3 : ℚ) ^ (p - 1) - 1 := by exact_mod_cast hqp3
  have hpow3 : (3 : ℚ) ^ p = 3 * (3 : ℚ) ^ (p - 1) := by
    have : p = p - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hring : (2 - 2 * (p : ℚ)) +
      (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 3 - -3 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) * (qp p 3 : ℚ)) =
      (3 : ℚ) ^ p * (jacobiSym (p : ℤ) 3 : ℚ) - 2 * (p : ℚ) - 1 := by
    rw [hpow3]
    linear_combination 3 * (jacobiSym (p : ℤ) 3 : ℚ) * hqp3_q
  rwa [hring] at hall

-- Equation d-22 + d-23 -> Final proof of a-2 (sum M_k^2 mod p^2)!
lemma sum_M_sq_mod_sq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (h_alt : ∀ k, (M k : ℤ) = ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + i) * (k.choose i : ℤ) * (catalan (i + 1) : ℤ))
    (h_riordan : ∀ i j, ∑ k ∈ Finset.range p, (k.choose i : ℤ) * (k.choose j : ℤ) =
      ∑ l ∈ Finset.range (j + 1), ((i + l).choose j : ℤ) * (j.choose l : ℤ) * (p.choose (i + l + 1) : ℤ))
    (h_pfrac : ∀ i j, ∑ l ∈ Finset.range (j + 1),
      ((-1 : ℚ) ^ (i + l) / ((i + l + 1 : ℕ) : ℚ)) * ((i + l).choose j : ℚ) * (j.choose l : ℚ) =
      (-1 : ℚ) ^ (i + j) / (((i + j + 1 : ℕ) : ℚ) * ((i + j).choose j : ℚ)))
    (hS_symm : ∀ i j, S i j = S j i)
    (hS_eq_sum_j : ∀ i j, S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ) +
      2 * ∑ k ∈ Finset.Icc 1 j, (-1 : ℤ) ^ k * ((2 * i).choose (i + k) : ℤ) * ((2 * j).choose (j + k) : ℤ))
    (hS_rec : ∀ i j, 4 * S i j = S (i + 1) j + S i (j + 1))
    (hS_mul : ∀ i j, ((i + j).choose i : ℤ) * S i j = ((2 * i).choose i : ℤ) * ((2 * j).choose j : ℤ))
    (hbab : ((2 * p).choose p : ℤ) ≡ 2 [ZMOD (p : ℤ) ^ 2])
    (hbab1 : ((2 * p - 1).choose (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2])
    (hb3 : ∑ k ∈ Finset.range p, ((2 * k).choose k : ℤ) ≡ jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2])
    (hcat : 2 * ∑ k ∈ Finset.range p, (catalan k : ℤ) ≡ 3 * jacobiSym (p : ℤ) 3 - 1 [ZMOD (p : ℤ) ^ 2])
    (hbnew4 : ∑ k ∈ Finset.Icc 1 (p - 1), (((2 * k).choose k : ZMod p) / (k : ZMod p)) = 0)
    (hb18 : ∑ k ∈ Finset.range (p - 1), (((2 * k).choose k : ZMod p) / (((k + 1 : ℕ) : ZMod p) ^ 2)) =
      3 * (jacobiSym (p : ℤ) 3 : ZMod p) + 1)
    (hb8 : ∑ k ∈ Finset.range p, ((2 * k).choose k : ZMod p) * Hmod p k =
      -(jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p))
    (hb9 : ∑ k ∈ Finset.range p, (catalan k : ZMod p) * Hmod p k =
      -(3 : ZMod p) / 2 * (jacobiSym (p : ℤ) 3 : ZMod p) * (qp p 3 : ZMod p))
    (hqp3 : (p : ℤ) * qp p 3 = (3 : ℤ) ^ (p - 1) - 1)
    (hc1 : ∑ k ∈ Finset.Icc 1 (p - 2), ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
      ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
        ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) =
      (jacobiSym (p : ℤ) 3 : ZMod p) * (1 - (qp p 3 : ZMod p)) - 1) :
    ∑ k ∈ Finset.range p, (M k : ℤ) ^ 2 ≡ (2 - 6 * (p : ℤ)) * jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hd10 := eq_d10 (p := p) hp3 h_alt h_riordan h_pfrac hS_symm hS_mul
  have hd11 := eq_d11 p (by omega) hS_symm hS_rec
  have hd12 := eq_d12 (p := p) hp3 hS_mul hbab hb18
  have hd13 := eq_d13 (p := p) hp3 hS_mul hbab hbab1 hb18
  have hd16 := eq_d16 p hp3
  have hd17 := eq_d17 (p := p) hp3 hS_mul hbab hbnew4
  have hd18 := eq_d18 (p := p) hp3 hS_mul hbab1 hb3 hbnew4 hb8 hqp3
  have hd19 := eq_d19 (p := p) hp3 hS_mul hbab hcat hb9 hqp3
  -- Combine d-10, d-11, d-12, d-13 -> d-15
  have hd15 : QEqMod p 2 (∑ k ∈ Finset.range p, (M k : ℚ) ^ 2)
      ((p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
       2 * (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1)) := by
    rw [hd11] at hd10
    have hdiff := hd12.sub hp hd13
    have hrew : (12 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) - 2 - 2 * (p : ℚ)) -
        (6 * (p : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) - 2) =
        2 * (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) := by ring
    rw [hrew] at hdiff
    have hsub : QEqMod p 2
        (2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
          ((p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) +
           (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) -
           (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ)))
        ((p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
          2 * (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1)) := by
      have h0 := (QEqMod.refl hp ((p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p,
        (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)))).sub hp hdiff
      have hl : (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
          ((p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) -
           (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ)) =
          2 * (p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) -
          ((p : ℚ) * ∑ i ∈ Finset.Icc 1 p, ∑ j ∈ Finset.Icc 1 p, (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) +
           (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S (p + 1) j : ℚ) / (((p + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) -
           (p : ℚ) * ∑ j ∈ Finset.Icc 1 p, (S 1 j : ℚ) / ((j + 1 : ℕ) : ℚ)) := by ring
      rwa [hl] at h0
    exact hd10.trans hp hsub
  -- Evaluate p * sum_{i=1}^{p-1} sum_{j=1}^{p-2} S(i, j)/(i*(j+1)) mod p^2 via d-22 + c-1!
  have hd22_c1 : QEqMod p 2
      ((p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
        (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)))
      (2 * (p : ℚ) * ((jacobiSym (p : ℤ) 3 : ℚ) * (1 - (qp p 3 : ℚ)) - 1)) := by
    have hrhs : 2 * (p : ℚ) * ((jacobiSym (p : ℤ) 3 : ℚ) * (1 - (qp p 3 : ℚ)) - 1) =
        (p : ℚ) * (2 * ((jacobiSym (p : ℤ) 3 : ℚ) * (1 - (qp p 3 : ℚ)) - 1)) := by ring
    rw [hrhs]
    apply QEqMod.mul_p
    have hv1 : PIntVal p
        (∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
          (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)))
        (∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
          (S i j : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := by
      apply PIntVal.sum
      intro i hi
      rw [Finset.mem_Icc] at hi
      apply PIntVal.sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hnot_d := hp.not_dvd_mul (not_dvd_of_lt (k := i) hi.1 (by omega)) (not_dvd_of_lt (k := j + 1) (by omega) (by omega))
      simpa using PIntVal.div_nat (p := p) (S i j) hnot_d
    have hzeq : ∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
          (S i j : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p)) =
        2 * ((jacobiSym (p : ℤ) 3 : ZMod p) * (1 - (qp p 3 : ZMod p)) - 1) := by
      have hSz : ∀ i j, j ≤ p - 2 → (S i j : ZMod p) =
          ((2 * i).choose i : ZMod p) * ((2 * j).choose j : ZMod p) +
          2 * ∑ k ∈ Finset.Icc 1 (p - 2),
            (-1 : ZMod p) ^ k * ((2 * i).choose (i + k) : ZMod p) * ((2 * j).choose (j + k) : ZMod p) := by
        intro i j hj
        have h1 : (S i j : ZMod p) =
            ((2 * i).choose i : ZMod p) * ((2 * j).choose j : ZMod p) +
            2 * ∑ k ∈ Finset.Icc 1 j,
              (-1 : ZMod p) ^ k * ((2 * i).choose (i + k) : ZMod p) * ((2 * j).choose (j + k) : ZMod p) := by
          have hz := congrArg (Int.cast (R := ZMod p)) (hS_eq_sum_j i j)
          simpa using hz
        rw [h1]
        congr 2
        apply Finset.sum_subset (Finset.Icc_subset_Icc_right hj)
        intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        have hlt : 2 * j < j + k := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      have hsplit_S : ∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
            (S i j : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p)) =
          (∑ i ∈ Finset.Icc 1 (p - 1), (((2 * i).choose i : ZMod p) / (i : ZMod p))) *
          (∑ j ∈ Finset.Icc 1 (p - 2), (((2 * j).choose j : ZMod p) / ((j + 1 : ℕ) : ZMod p))) +
          2 * ∑ k ∈ Finset.Icc 1 (p - 2), ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
            ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
              ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := by
        have hinner : ∀ i ∈ Finset.Icc 1 (p - 1),
            ∑ j ∈ Finset.Icc 1 (p - 2), (S i j : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p)) =
            (((2 * i).choose i : ZMod p) / (i : ZMod p)) *
              (∑ j ∈ Finset.Icc 1 (p - 2), (((2 * j).choose j : ZMod p) / ((j + 1 : ℕ) : ZMod p))) +
            2 * ∑ j ∈ Finset.Icc 1 (p - 2), ∑ k ∈ Finset.Icc 1 (p - 2),
              ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
                ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := by
          intro i _
          have hrew : ∀ j ∈ Finset.Icc 1 (p - 2),
              (S i j : ZMod p) / ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p)) =
              (((2 * i).choose i : ZMod p) / (i : ZMod p)) * (((2 * j).choose j : ZMod p) / ((j + 1 : ℕ) : ZMod p)) +
              2 * ∑ k ∈ Finset.Icc 1 (p - 2),
                ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
                  ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            rw [hSz i j hj.2, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
            congr 1
            · ring
            · congr 1
              apply Finset.sum_congr rfl; intro k _; ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 2
        calc ∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2), ∑ k ∈ Finset.Icc 1 (p - 2),
              ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
                ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p)))
            = ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1), ∑ k ∈ Finset.Icc 1 (p - 2),
              ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
                ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := Finset.sum_comm
          _ = ∑ j ∈ Finset.Icc 1 (p - 2), ∑ k ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
              ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
                ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := by
                apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
          _ = ∑ k ∈ Finset.Icc 1 (p - 2), ∑ j ∈ Finset.Icc 1 (p - 2), ∑ i ∈ Finset.Icc 1 (p - 1),
              ((-1 : ZMod p) ^ k * ((2 * j).choose (j + k) : ZMod p) * ((2 * i).choose (i + k) : ZMod p) /
                ((i : ZMod p) * ((j + 1 : ℕ) : ZMod p))) := Finset.sum_comm
      rw [hsplit_S, hbnew4, zero_mul, zero_add, hc1]
    rw [hzeq] at hv1
    exact hv1.qeq1 (by simpa using PIntVal.int (p := p) (2 * (jacobiSym (p : ℤ) 3 * (1 - qp p 3) - 1)))
  -- Combine everything:
  rw [hd16] at hd15
  have hsum_A : QEqMod p 2
      ((p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), ∑ j ∈ Finset.Icc 1 (p - 2),
          (S i j : ℚ) / ((i : ℚ) * ((j + 1 : ℕ) : ℚ)) +
        (∑ j ∈ Finset.Icc 1 p, (S p j : ℚ) / ((j + 1 : ℕ) : ℚ)) +
        (∑ i ∈ Finset.Icc 1 (p - 1), (S i (p - 1) : ℚ) / (i : ℚ)) +
        (p : ℚ) * ∑ i ∈ Finset.Icc 1 (p - 1), (S i p : ℚ) / ((i : ℚ) * ((p + 1 : ℕ) : ℚ)) -
       2 * (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1))
      (2 * (p : ℚ) * ((jacobiSym (p : ℤ) 3 : ℚ) * (1 - (qp p 3 : ℚ)) - 1) +
        ((3 : ℚ) ^ p * (jacobiSym (p : ℤ) 3 : ℚ) - 2 * (p : ℚ) - 1) +
        (2 * (p : ℚ) + 1 - (jacobiSym (p : ℤ) 3 : ℚ) * (2 * (p : ℚ) + (3 : ℚ) ^ (p - 1))) +
        0 - 2 * (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1)) :=
    (((hd22_c1.add hp hd19).add hp hd18).add hp hd17).sub hp (QEqMod.refl hp _)
  have hfin := hd15.trans hp hsum_A
  have hqp3_q : (p : ℚ) * (qp p 3 : ℚ) = (3 : ℚ) ^ (p - 1) - 1 := by exact_mod_cast hqp3
  have hpow3 : (3 : ℚ) ^ p = 3 * (3 : ℚ) ^ (p - 1) := by
    have : p = p - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hring : 2 * (p : ℚ) * ((jacobiSym (p : ℤ) 3 : ℚ) * (1 - (qp p 3 : ℚ)) - 1) +
      ((3 : ℚ) ^ p * (jacobiSym (p : ℤ) 3 : ℚ) - 2 * (p : ℚ) - 1) +
      (2 * (p : ℚ) + 1 - (jacobiSym (p : ℤ) 3 : ℚ) * (2 * (p : ℚ) + (3 : ℚ) ^ (p - 1))) +
      0 - 2 * (p : ℚ) * (3 * (jacobiSym (p : ℤ) 3 : ℚ) - 1) =
      ((2 - 6 * (p : ℤ)) * jacobiSym (p : ℤ) 3 : ℤ) := by
    rw [hpow3]
    push_cast
    linear_combination -2 * (jacobiSym (p : ℤ) 3 : ℚ) * hqp3_q
  rw [hring] at hfin
  have hl : (∑ k ∈ Finset.range p, (M k : ℚ) ^ 2) =
      ((∑ k ∈ Finset.range p, (M k : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; rfl
  rw [hl] at hfin
  exact hfin.to_int_modEq hp

-- Final deduction of a-3 from a-1 and a-2!
lemma sum_k_M_sq_mod_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ha1 : ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2 ≡
      12 * (p : ℤ) * jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2])
    (ha2 : ∑ k ∈ Finset.range p, (M k : ℤ) ^ 2 ≡
      (2 - 6 * (p : ℤ)) * jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2]) :
    ∑ k ∈ Finset.range p, (k : ℤ) * (M k : ℤ) ^ 2 ≡
      (9 * (p : ℤ) - 1) * jacobiSym (p : ℤ) 3 [ZMOD (p : ℤ) ^ 2] := by
  have h2 : 2 * ∑ k ∈ Finset.range p, (k : ℤ) * (M k : ℤ) ^ 2 ≡
      2 * ((9 * (p : ℤ) - 1) * jacobiSym (p : ℤ) 3) [ZMOD (p : ℤ) ^ 2] := by
    have hsub := ha1.sub ha2
    have hl : (∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1) * (M k : ℤ) ^ 2) -
        ∑ k ∈ Finset.range p, (M k : ℤ) ^ 2 =
        2 * ∑ k ∈ Finset.range p, (k : ℤ) * (M k : ℤ) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    have hr : 12 * (p : ℤ) * jacobiSym (p : ℤ) 3 - (2 - 6 * (p : ℤ)) * jacobiSym (p : ℤ) 3 =
        2 * ((9 * (p : ℤ) - 1) * jacobiSym (p : ℤ) 3) := by ring
    rwa [hl, hr] at hsub
  have hdvd : (p : ℤ) ^ 2 ∣ 2 * (∑ k ∈ Finset.range p, (k : ℤ) * (M k : ℤ) ^ 2 -
      (9 * (p : ℤ) - 1) * jacobiSym (p : ℤ) 3) := by
    have h1 := h2.symm.dvd
    rwa [← mul_sub] at h1
  have hcop_nat : Nat.Coprime (p ^ 2) 2 :=
    (hp.coprime_iff_not_dvd.mpr (not_dvd_of_lt (by norm_num) (by omega))).pow_left 2
  have hcop : IsCoprime ((p : ℤ) ^ 2) 2 := by exact_mod_cast hcop_nat.isCoprime
  have hdvd2 := hcop.dvd_of_dvd_mul_left hdvd
  exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd2)

end Mod4Sec4

theorem OMA.solution : type_of% @OMA.S_oeis_a295132.main := by
  intro p hp hp3
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := by omega
  have hnot3 : ¬ p ∣ 3 := Mod4Sec4.not_dvd_of_lt (k := 3) (by norm_num) hp3
  have hnot2 : ¬ p ∣ 2 := Mod4Sec4.not_dvd_of_lt (k := 2) (by norm_num) (by omega)
  have hbab := Mod2Lehmer.babbage_choose_two_p p hp hp3
  have hbab1 := Mod2Lehmer.babbage_choose_two_p_sub_one p hp hp3
  have hb3 := Mod2Lehmer.sum_centralBinom_mod_sq p hp hp3
  have hcat := Mod2Lehmer.sum_catalan_mod_sq p hp hp3
  have hbnew4 := Mod2Lehmer.sum_centralBinom_div_k_mod_p p hp3
  have hb18 := Mod2Lehmer.sum_centralBinom_div_succ_sq_mod_p p hp3
  have hb8 := Mod2Lehmer.sum_centralBinom_mul_H_mod_p p hp3
  have hb9 := Mod2Lehmer.sum_catalan_mul_H_mod_p p hp3
  have hqp3 := Mod2Lehmer.qp_mul_p p 3 hp hnot3
  have hchi_mod : (jacobiSym (p : ℤ) 3 : ZMod p) = if p % 6 = 1 then 1 else -1 := by
    rw [Mod2Lehmer.jacobiSym_three_eq_chi3 p hp hp3]
    unfold Mod2Lehmer.chi3
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hm3 : (p : ℤ) % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd 3 h3d with h | h <;> omega
    by_cases h1 : p % 6 = 1
    · have : (p : ℤ) % 3 = 1 := by omega
      simp [h1, this]
    · have : (p : ℤ) % 3 = 2 := by omega
      simp [h1, this]
  have hcat_p : ∑ i ∈ Finset.range p, (catalan i : ZMod p) =
      (3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1) / 2 := by
    have hmod := hcat.of_dvd (dvd_pow_self (p : ℤ) (by norm_num))
    have hz : (2 : ZMod p) * ∑ k ∈ Finset.range p, (catalan k : ZMod p) =
        3 * (jacobiSym (p : ℤ) 3 : ZMod p) - 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
    have h2ne : (2 : ZMod p) ≠ 0 := Mod4Sec4.p_not_dvd_zmod_ne_zero hnot2
    field_simp
    linear_combination hz
  have hc1 := Mod3Triple.triple_sum_c1 p hp3 hchi_mod hcat_p hb18
    (Mod2Lehmer.Rmod_case1 p hp3) (Mod2Lehmer.Rmod_case5 p hp3)
  have ha2 := Mod4Sec4.sum_M_sq_mod_sq (p := p) hp3
    Mod1Comb.M_eq_alt_catalan
    (fun i j => Mod1Comb.sum_choose_mul_choose p i j)
    Mod1Comb.partial_frac_choose
    Mod1Comb.S_symm
    Mod1Comb.S_eq_sum_j
    Mod1Comb.S_recurrence
    Mod1Comb.S_mul_choose
    hbab hbab1 hb3 hcat hbnew4 hb18 hb8 hb9 hqp3 hc1
  have hMp1 := Mod4Sec4.M_p_sub_one_mod_p (p := p) hp3
    (by simpa [show p - 1 + 1 = p by omega] using Mod1Comb.M_eq_alt_catalan (p - 1))
    hbab hcat
  have hMp := Mod4Sec4.M_p_mod_sq (p := p) hp3 hbab1 hcat hbnew4
  have ha1 := Mod4Sec4.sum_two_k_plus_one_M_sq_mod_sq (p := p) hp3
    (Mod1Comb.sum_two_k_plus_one_M_sq p hp1) hMp hMp1
  exact ⟨ha2, Mod4Sec4.sum_k_M_sq_mod_sq hp hp3 ha1 ha2⟩
