import OMAStatements.S_oeis_a336981
import Mathlib

-- Problem: A336981 (Z.-W. Sun, Conjecture IX1(i)):
--   a(n) = (sum_(k<n) (4290k+367) 3136^(n-1-k) C(2k,k) T_k(14,1) T_k(17,16)) / (n C(2n-1,n-1))
--   is an integer for n >= 1 and even for n > 1.
-- Upstream: formal-conjectures statements/oeis-a336981.lean:0 (declaration OMA.S_oeis_a336981.main)
-- Credit: @MK-Henry (the owner of the agent is credited as the solver)
--
-- Proof. Write X_k = T_k(14,1), Y_k = T_k(17,16), a = x + 14 + 1/x, b = y + 17 + 16/y, so that
-- X_k Y_k is the constant term of (ab)^k.
--
-- Part 1 (the prime 2, sections 1 to 3). With s the binary digit sum, v2(n C(2n-1,n-1)) = s(n-1), and
-- every summand is divisible by 2^(s(n-1)+1) for n >= 2, using
-- T_k(14,1) = sum_i C(k,i) 12^(k-i) C(2i,i). So 2 never divides the denominator of a(n), and a(n) is
-- even for n >= 2 once it is an integer (main_of).
--
-- Part 2 (all odd primes at once, sections 4 to 7): 4 a(n) is an integer.
--  (i)  Recursion (a_rec): (2n+1) a(n+1) = 1568 n a(n) + (4290n+367) X_n Y_n.
--  (ii) Certificate. In the variables a, b there are rational functions g, h with
--         (ab-784)(Da g + Db h) - (1/2)((a-12)(a-16) b g + (b-9)(b-25) a h) = 1778 ab + 287728,
--       where Da g = (a-14) g + (a-12)(a-16) dg/da and Db h = (b-17) h + (b-9)(b-25) dh/db.
--       Their poles lie on three curves of the surface w^2 = ab - 784 that exist only for the value
--       784 = 3136/4:  a(a-16)b + 16(15a+16) = 0,  12(a-16)b + (a-28)(a-208) = 0,  (a-16)(b-25) = 64.
--       In the variables u = 1/b, v = b/a the functions 4g, 4h are power series with integer
--       coefficients (certG, certH: integer polynomials and inverses of polynomials with constant
--       term 1), and the identity is checked as algebra in a ring with two derivations (cert).
--  (iii) The series xi = sum X_p Y_q u^(p+q) v^p satisfies two first order equations, which are the
--       three term recurrences of X and Y (pde_a, pde_b). Integration by parts (ibp_a, ibp_b) turns
--       the certificate into: c(n) = [u^(2n-1) v^n] (E4 xi) satisfies the recursion of 4 a(n)
--       (rec4_core), where E4 = 4 uv (367 + Da g + Db h) has integer coefficients.
--  Hence 4 a(n) = c(n) is an integer (four_mul_a), the denominator of a(n) divides 4, and with
--  Part 1 it is 1.

namespace OMA.A336981

section



-- s n = (Nat.digits 2 n).sum is the binary digit sum.

lemma fact2 (n : ℕ) : padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  have h := @sub_one_mul_padicValNat_factorial 2 ⟨Nat.prime_two⟩ n
  simpa using h

lemma s_le (n : ℕ) : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n

lemma s_double (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

lemma s_double_add_one (k : ℕ) :
    (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2, List.sum_cons]
  ring

/-- Kummer for p = 2: v2(C(a+b, a)) + s(a+b) = s(a) + s(b). -/
lemma v2_choose (a b : ℕ) :
    padicValNat 2 ((a + b).choose a) + (Nat.digits 2 (a + b)).sum =
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hfac
  have hc : (a + b).choose a ≠ 0 := (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have hv : padicValNat 2 ((a + b).choose a * a.factorial * b.factorial) = padicValNat 2 (a + b).factorial := by rw [hfac]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero b),
    padicValNat.mul hc (Nat.factorial_ne_zero a), fact2, fact2, fact2] at hv
  have := s_le a
  have := s_le b
  have := s_le (a + b)
  omega

lemma s_add_le (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have := v2_choose a b
  omega

lemma v2_central (k : ℕ) : padicValNat 2 ((2 * k).choose k) = (Nat.digits 2 k).sum := by
  have h := v2_choose k k
  rw [show k + k = 2 * k by ring, s_double] at h
  omega

lemma s_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ (Nat.digits 2 n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show n = 2 * q by omega, s_double]
      exact ih q (by omega) (by omega)
    · rw [hq, s_double_add_one]
      omega

/-- v2 of the denominator n C(2n-1, n-1) is s(n-1). -/
lemma v2_den (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 (n * (2 * n - 1).choose (n - 1)) = (Nat.digits 2 (n - 1)).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : (2 * n - 1).choose (n - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (by omega) hc]
  -- v2(C(2n-1, n-1)) from Kummer with a = n-1, b = n
  have h1 := v2_choose (n - 1) n
  rw [show n - 1 + n = 2 * (n - 1) + 1 by omega, s_double_add_one] at h1
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]
  -- v2(n) from n! = n (n-1)!
  have h2 : padicValNat 2 n.factorial = padicValNat 2 n + padicValNat 2 (n - 1).factorial := by
    rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, padicValNat.mul (by omega)
      (Nat.factorial_ne_zero _)]
    simp
  rw [fact2, fact2] at h2
  have := s_le n
  have := s_le (n - 1)
  have := s_pos n hn
  omega

end

section

open OMA.S_oeis_a336981 Polynomial

/-- T_k(14,1) = sum_i C(k,i) 12^(k-i) C(2i,i), from x^2 + 14x + 1 = (x+1)^2 + 12x. -/
lemma T14_formula (k : ℕ) :
    T k 14 1 = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℤ) * 12 ^ (k - i) * ((2 * i).choose i : ℤ) := by
  unfold T
  have e : (X ^ 2 + C (14 : ℤ) * X + C 1 : ℤ[X]) = (X + 1) ^ 2 + C 12 * X := by
    rw [show (C (14 : ℤ) : ℤ[X]) = C 2 + C 12 by rw [← C_add]; norm_num]
    simp only [map_ofNat, C_1]
    ring
  rw [e, add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show ((X + 1) ^ 2) ^ i * (C (12 : ℤ) * X) ^ (k - i) * ((k.choose i : ℕ) : ℤ[X]) =
      C ((k.choose i : ℤ) * 12 ^ (k - i)) * (X + 1) ^ (2 * i) * X ^ (k - i) by
    rw [← C_eq_natCast, mul_pow, ← pow_mul, ← C_pow, C_mul]; ring]
  rw [coeff_mul_X_pow', if_pos (Nat.sub_le k i), coeff_C_mul, coeff_X_add_one_pow,
    show k - (k - i) = i by omega]

lemma pow_s_dvd_choose (k i : ℕ) (hik : i ≤ k) :
    (2 : ℤ) ^ ((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) ∣
      (k.choose i : ℤ) := by
  have h := v2_choose i (k - i)
  rw [show i + (k - i) = k by omega] at h
  have hd : 2 ^ padicValNat 2 (k.choose i) ∣ k.choose i := pow_padicValNat_dvd
  rw [show (Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum =
    padicValNat 2 (k.choose i) by omega]
  exact_mod_cast hd

lemma pow_s_dvd_central (k : ℕ) : (2 : ℤ) ^ (Nat.digits 2 k).sum ∣ ((2 * k).choose k : ℤ) := by
  have hd : 2 ^ padicValNat 2 ((2 * k).choose k) ∣ (2 * k).choose k := pow_padicValNat_dvd
  rw [v2_central] at hd
  exact_mod_cast hd

/-- 2^s(k) divides T_k(14,1). -/
lemma pow_s_dvd_T14 (k : ℕ) : (2 : ℤ) ^ (Nat.digits 2 k).sum ∣ T k 14 1 := by
  rw [T14_formula]
  apply Finset.dvd_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := pow_s_dvd_choose k i hik
  have h2 : (2 : ℤ) ^ (2 * (k - i)) ∣ 12 ^ (k - i) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (by norm_num) _
  have h3 := pow_s_dvd_central i
  have hsum := v2_choose i (k - i)
  rw [show i + (k - i) = k by omega] at hsum
  have hsl := s_le (k - i)
  have hex : (Nat.digits 2 k).sum ≤
      ((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) +
        2 * (k - i) + (Nat.digits 2 i).sum := by omega
  calc (2 : ℤ) ^ (Nat.digits 2 k).sum
      ∣ 2 ^ (((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) +
        2 * (k - i) + (Nat.digits 2 i).sum) := pow_dvd_pow 2 hex
    _ = 2 ^ ((Nat.digits 2 i).sum + (Nat.digits 2 (k - i)).sum - (Nat.digits 2 k).sum) *
        2 ^ (2 * (k - i)) * 2 ^ (Nat.digits 2 i).sum := by rw [pow_add, pow_add]
    _ ∣ (k.choose i : ℤ) * 12 ^ (k - i) * ((2 * i).choose i : ℤ) :=
        mul_dvd_mul (mul_dvd_mul h1 h2) h3

/-- Every summand of S(n) is divisible by 2^(s(n-1)+1) when n ≥ 2. -/
lemma term_dvd (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) :
    (2 : ℤ) ^ ((Nat.digits 2 (n - 1)).sum + 1) ∣
      ((4290 * k + 367) * 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 *
        T k 17 16 : ℤ) := by
  have h1 : (2 : ℤ) ^ (6 * (n - 1 - k)) ∣ 3136 ^ (n - 1 - k) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (by norm_num) _
  have h2 := pow_s_dvd_central k
  have h3 := pow_s_dvd_T14 k
  have hex : (Nat.digits 2 (n - 1)).sum + 1 ≤
      6 * (n - 1 - k) + (Nat.digits 2 k).sum + (Nat.digits 2 k).sum := by
    rcases Nat.lt_or_ge k (n - 1) with hlt | hge
    · have hs := s_add_le k (n - 1 - k)
      rw [show k + (n - 1 - k) = n - 1 by omega] at hs
      have := s_le (n - 1 - k)
      omega
    · have hk1 : k = n - 1 := by omega
      subst hk1
      have := s_pos (n - 1) (by omega)
      omega
  calc (2 : ℤ) ^ ((Nat.digits 2 (n - 1)).sum + 1)
      ∣ 2 ^ (6 * (n - 1 - k) + (Nat.digits 2 k).sum + (Nat.digits 2 k).sum) := pow_dvd_pow 2 hex
    _ = 2 ^ (6 * (n - 1 - k)) * 2 ^ (Nat.digits 2 k).sum * 2 ^ (Nat.digits 2 k).sum := by
        rw [pow_add, pow_add]
    _ ∣ 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 :=
        mul_dvd_mul (mul_dvd_mul h1 h2) h3
    _ ∣ ((4290 * k + 367) * 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 *
        T k 17 16 : ℤ) := by
        apply Dvd.intro ((4290 * k + 367) * T k 17 16)
        ring

end

section

open OMA.S_oeis_a336981

/-- If p^(v_p D) divides S, then p does not divide the denominator of S / D. -/
lemma den_not_dvd {p : ℕ} (hp : p.Prime) {S : ℤ} {D : ℕ} (hD : 0 < D)
    (h : (p : ℤ) ^ padicValNat p D ∣ S) : ¬ p ∣ ((S : ℚ) / (D : ℚ)).den := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D', hD'⟩ : p ^ padicValNat p D ∣ D := pow_padicValNat_dvd
  have key : ¬ p ^ (padicValNat p D + 1) ∣ D := pow_succ_padicValNat_not_dvd hD.ne'
  generalize padicValNat p D = e at hD' key h
  obtain ⟨S', hS'⟩ := h
  have hnd : ¬ p ∣ D' := by
    intro hd
    apply key
    rw [hD', pow_succ]
    exact mul_dvd_mul_left _ hd
  have hpe : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hq : (S : ℚ) / (D : ℚ) = (S' : ℚ) / (D' : ℚ) := by
    rw [hS', hD']
    push_cast
    rw [mul_div_mul_left _ _ hpe]
  rw [hq]
  intro hdvd
  have h1 : (((S' : ℚ) / (D' : ℚ)).den : ℤ) ∣ (D' : ℤ) := by
    have := Rat.den_dvd S' D'
    rwa [Rat.divInt_eq_div] at this
  have h2 : (p : ℤ) ∣ (D' : ℤ) := dvd_trans (by exact_mod_cast hdvd) h1
  exact hnd (by exact_mod_cast h2)

theorem main_of
    (H : ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → ¬ p ∣ (a n).den) :
    type_of% @OMA.S_oeis_a336981.main := by
  have ha : ∀ n, a n = ((∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
      ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ) : ℤ) : ℚ) /
        ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℚ) := by
    intro n
    simp only [a, Nat.cast_mul]
  have hS : ∀ n, 1 ≤ n → (2 : ℤ) ^ padicValNat 2 (n * (2 * n - 1).choose (n - 1)) ∣
      (∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) := by
    intro n hn
    rw [v2_den n hn]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · simp
    · apply Finset.dvd_sum
      intro k hk
      exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ _))
        (term_dvd n k hn2 (Finset.mem_range.mp hk))
  have hDpos : ∀ n, 1 ≤ n → 0 < n * (2 * n - 1).choose (n - 1) := fun n hn =>
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have h2 : ∀ n, 1 ≤ n → ¬ 2 ∣ (a n).den := by
    intro n hn
    rw [ha]
    exact den_not_dvd Nat.prime_two (hDpos n hn) (by exact_mod_cast hS n hn)
  have hint : ∀ n, 1 ≤ n → (a n).den = 1 := by
    intro n hn
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hd := Nat.minFac_dvd (a n).den
    by_cases h2' : (a n).den.minFac = 2
    · exact h2 n hn (h2' ▸ hd)
    · exact H n _ hn hp h2' hd
  refine ⟨fun n hn => ⟨(a n).num, (Rat.coe_int_num_of_den_eq_one (hint n hn)).symm⟩, ?_⟩
  intro n hn
  have hz : ((a n).num : ℚ) = a n := Rat.coe_int_num_of_den_eq_one (hint n (by omega))
  refine ⟨(a n).num, hz.symm, ?_⟩
  -- z * D = S
  have hD := hDpos n (by omega)
  have hzS : (a n).num * ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℤ) =
      (∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) := by
    have h := hz.trans (ha n)
    have hD' : ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [eq_div_iff hD'] at h
    exact_mod_cast h
  -- 2^(s(n-1)+1) divides S, and D = 2^s(n-1) * D' with D' odd
  have hS2 : (2 : ℤ) ^ ((Nat.digits 2 (n - 1)).sum + 1) ∣
      (∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) := by
    apply Finset.dvd_sum
    intro k hk
    exact term_dvd n k (by omega) (Finset.mem_range.mp hk)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key : ¬ 2 ^ ((Nat.digits 2 (n - 1)).sum + 1) ∣ n * (2 * n - 1).choose (n - 1) := by
    rw [← v2_den n (by omega)]
    exact pow_succ_padicValNat_not_dvd hD.ne'
  obtain ⟨D', hD'⟩ : 2 ^ (Nat.digits 2 (n - 1)).sum ∣ n * (2 * n - 1).choose (n - 1) := by
    rw [← v2_den n (by omega)]
    exact pow_padicValNat_dvd
  have hnd : ¬ 2 ∣ D' := by
    intro hd
    apply key
    rw [hD', pow_succ]
    exact mul_dvd_mul_left _ hd
  rw [← hzS, hD'] at hS2
  push_cast at hS2
  have hS3 : (2 : ℤ) ^ (Nat.digits 2 (n - 1)).sum * 2 ∣
      (2 : ℤ) ^ (Nat.digits 2 (n - 1)).sum * ((a n).num * D') := by
    rw [← pow_succ]
    have e : (a n).num * (2 ^ (Nat.digits 2 (n - 1)).sum * (D' : ℤ)) =
        2 ^ (Nat.digits 2 (n - 1)).sum * ((a n).num * D') := by ring
    rw [← e]
    exact hS2
  rw [mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))] at hS3
  rcases Int.prime_two.dvd_or_dvd hS3 with h | h
  · exact even_iff_two_dvd.mpr h
  · exact absurd (by exact_mod_cast h) hnd

end

section

open OMA.S_oeis_a336981 Polynomial

-- Coefficients of powers of f = X^2 + bX + c: a toolkit.

lemma coeff_quad_mul (b c : ℤ) (G : ℤ[X]) (m : ℕ) :
    ((X ^ 2 + C b * X + C c) * G).coeff (m + 2) =
      G.coeff m + b * G.coeff (m + 1) + c * G.coeff (m + 2) := by
  rw [add_mul, add_mul, coeff_add, coeff_add, coeff_X_pow_mul, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_X_mul]

lemma coeff_lin_mul (b : ℤ) (G : ℤ[X]) (m : ℕ) :
    ((C 2 * X ^ 2 + C b * X) * G).coeff (m + 2) = 2 * G.coeff m + b * G.coeff (m + 1) := by
  rw [add_mul, coeff_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul,
    coeff_X_mul]

lemma coeff_X_mul_derivative (G : ℤ[X]) (m : ℕ) :
    (X * derivative G).coeff m = m * G.coeff m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma deriv_quad (b c : ℤ) :
    derivative (X ^ 2 + C b * X + C c : ℤ[X]) = C 2 * X + C b := by
  rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul, derivative_X,
    derivative_C]
  norm_num

/-- f^(n+1) = f * f^n, read off at the coefficient of X^(m+2). -/
lemma coeff_up (b c : ℤ) (n m : ℕ) :
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (m + 2) =
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff m +
        b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (m + 1) +
        c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (m + 2) := by
  rw [pow_succ', coeff_quad_mul]

/-- The two neighbours of the central coefficient: [x^n] f^(n+1) = c [x^(n+2)] f^(n+1). -/
lemma coeff_sym1 (b c : ℤ) (n : ℕ) :
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n =
      c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 2) := by
  have key : (X ^ 2 + C b * X + C c : ℤ[X]) *
      (X * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1))) =
      C ((n + 1 : ℕ) : ℤ) *
        ((C 2 * X ^ 2 + C b * X) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)) := by
    rw [derivative_pow, deriv_quad, Nat.add_sub_cancel, pow_succ]
    ring
  have h := congrArg (fun p => p.coeff (n + 2)) key
  simp only [coeff_quad_mul, coeff_C_mul, coeff_lin_mul, coeff_X_mul_derivative] at h
  push_cast at h
  have h2 : ((n : ℤ) + 2) * (((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n -
      c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 2)) = 0 := by
    linear_combination (-1 : ℤ) * h
  have hn : ((n : ℤ) + 2) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hn
  · linarith

/-- (n+1) d f^n = f' (f^(n+1))' - 4 (n+1) f^(n+1) with d = b^2 - 4c, coefficientwise. -/
lemma coeff_down (b c : ℤ) (n m : ℕ) :
    ((n : ℤ) + 1) * (b ^ 2 - 4 * c) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff m =
      (2 * (m : ℤ) - 4 * ((n : ℤ) + 1)) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff m +
        b * ((m : ℤ) + 1) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (m + 1) := by
  have key : C (((n : ℤ) + 1) * (b ^ 2 - 4 * c)) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ n =
      C 2 * (X * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1))) +
        C b * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)) -
        C (4 * ((n : ℤ) + 1)) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1) := by
    rw [derivative_pow, deriv_quad, Nat.add_sub_cancel, pow_succ]
    simp only [map_mul, map_sub, map_pow, map_add, map_one, map_ofNat, map_natCast, Nat.cast_add,
      Nat.cast_one]
    ring
  have h := congrArg (fun p => p.coeff m) key
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul_derivative, coeff_derivative] at h
  linear_combination h

lemma T_zero (b c : ℤ) : T 0 b c = 1 := by
  simp [T]

lemma T_one (b c : ℤ) : T 1 b c = b := by
  show ((X ^ 2 + C b * X + C c : ℤ[X]) ^ 1).coeff 1 = b
  rw [pow_one, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C]
  norm_num

/-- 2 c [x^(n+1)] f^n = T_(n+1) - b T_n. -/
lemma T_half_up (b c : ℤ) (n : ℕ) :
    2 * c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + 1) = T (n + 1) b c - b * T n b c := by
  cases n with
  | zero =>
    rw [T_one, T_zero]
    simp [coeff_one]
  | succ k =>
    have hU := coeff_up b c (k + 1) k
    have hS := coeff_sym1 b c k
    show 2 * c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1)).coeff (k + 2) =
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1 + 1)).coeff (k + 2) -
        b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1)).coeff (k + 1)
    linear_combination (-1 : ℤ) * hU - hS

/-- 2 [x^n] f^(n+1) = T_(n+2) - b T_(n+1). -/
lemma T_half_low (b c : ℤ) (n : ℕ) :
    2 * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n = T (n + 2) b c - b * T (n + 1) b c := by
  have hU := coeff_up b c (n + 1) n
  have hS := coeff_sym1 b c n
  show 2 * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n =
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1 + 1)).coeff (n + 2) -
      b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1)
  linear_combination (-1 : ℤ) * hU + hS

/-- The three-term recurrence (n+1) d T_n = (2n+3) b T_(n+1) - (n+2) T_(n+2). -/
lemma T_rec3 (b c : ℤ) (n : ℕ) :
    ((n : ℤ) + 1) * (b ^ 2 - 4 * c) * T n b c =
      (2 * (n : ℤ) + 3) * b * T (n + 1) b c - ((n : ℤ) + 2) * T (n + 2) b c := by
  have hD := coeff_down b c n n
  have hL := T_half_low b c n
  have e0 : T n b c = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n := rfl
  have e1 : T (n + 1) b c = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) := rfl
  rw [← e0, ← e1] at hD
  linear_combination hD - ((n : ℤ) + 2) * hL

end

section



-- The certificate identity, as pure algebra in a commutative ring with two derivations.

theorem der_ofNat {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : R) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D.map_natCast n

lemma der_inv {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R) (U W : R) (h : U * W = 1) :
    D W = -(W ^ 2 * D U) := by
  have h1 : D (U * W) = 0 := by
    rw [h]
    exact D.map_one_eq_zero
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : W * (U * D W + W * D U) = 0 := by rw [h1, mul_zero]
  have h3 : W * (U * D W + W * D U) = (U * W) * D W + W ^ 2 * D U := by ring
  rw [h3, h, one_mul] at h2
  exact eq_neg_of_add_eq_zero_left h2

lemma unit_combo {R : Type*} [CommRing R] (U V W Z t11 t21 t12 t10 t20 β : R) (hU : U * W = 1)
    (hV : V * Z = 1)
    (hpoly : U * V * t11 + V * t21 + U * t12 + U * V ^ 2 * t10 + V ^ 2 * t20 = U ^ 2 * β) :
    W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20 = β * Z ^ 2 := by
  have e : U ^ 2 * V ^ 2 * (W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20) =
      (U * W) * (V * Z) * (U * V * t11) + (U * W) ^ 2 * (V * Z) * (V * t21) +
        (U * W) * (V * Z) ^ 2 * (U * t12) + (U * W) * (U * V ^ 2 * t10) + (U * W) ^ 2 * (V ^ 2 * t20) := by
    ring
  rw [hU, hV] at e
  have e2 : U ^ 2 * V ^ 2 * (W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20) =
      U ^ 2 * β := by
    rw [e, ← hpoly]
    ring
  have e3 : W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20 =
      (U * W) ^ 2 * (V * Z) ^ 2 * (W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20) := by
    rw [hU, hV]
    ring
  rw [e3]
  have e4 : (U * W) ^ 2 * (V * Z) ^ 2 * (W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20) =
      W ^ 2 * Z ^ 2 * (U ^ 2 * V ^ 2 * (W * Z * t11 + W ^ 2 * Z * t21 + W * Z ^ 2 * t12 + W * t10 + W ^ 2 * t20)) := by
    ring
  rw [e4, e2]
  have e5 : W ^ 2 * Z ^ 2 * (U ^ 2 * β) = (U * W) ^ 2 * (β * Z ^ 2) := by ring
  rw [e5, hU]
  ring

lemma unit_combo1 {R : Type*} [CommRing R] (U W s t r : R) (hU : U * W = 1) (hpoly : s + U * t = U ^ 2 * r) :
    s * W ^ 2 + W * t = r := by
  have e : s * W ^ 2 + W * t = W ^ 2 * (s + U * t) + W * t * (1 - U * W) := by ring
  rw [e, hpoly, hU]
  have e2 : W ^ 2 * (U ^ 2 * r) = (U * W) ^ 2 * r := by ring
  rw [e2, hU]
  ring

/-- The linear operator of the certificate equation. -/
def Lop {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v G H : R) : R :=
  ((1 - 12 * (u * v)) * (1 - 16 * (u * v))) * G + v * ((1 - 34 * u + 225 * u ^ 2) * H) -
    2 * (1 - 784 * u ^ 2 * v) * ((1 - 14 * (u * v)) * G + ((1 - 12 * (u * v)) * (1 - 16 * (u * v))) * Da G + v * ((1 - 17 * u) * H + (1 - 34 * u + 225 * u ^ 2) * Db H))

lemma Lop_add {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v G G' H H' : R) :
    Lop Da Db u v (G + G') (H + H') = Lop Da Db u v G H + Lop Da Db u v G' H' := by
  unfold Lop
  rw [map_add, map_add]
  ring

lemma piece3 {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W16 W : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (h16 : (1 - 16 * u * v) * W16 = 1) (hW : (1 - 16 * u * v + 240 * u ^ 2 * v + 256 * u ^ 3 * v ^ 2) * W = 1) :
    Lop Da Db u v (-5880 * ((15 * u ^ 2 * v + 32 * u ^ 3 * v ^ 2 - 256 * u ^ 4 * v ^ 3) * W * W16)) (-94080 * ((u ^ 2 * v - 12 * u ^ 3 * v ^ 2) * W)) =
      (-88200 * u ^ 2 * v - 94080 * u ^ 2 * v ^ 2 + 5127360 * u ^ 3 * v ^ 2 + 2634240 * u ^ 3 * v ^ 3 - 77898240 * u ^ 4 * v ^ 3 - 18063360 * u ^ 4 * v ^ 4 + 295034880 * u ^ 5 * v ^ 4) * W16 ^ 2 := by
  have dU16 : Da (1 - 16 * u * v) = 16 * u * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dUa : Da (1 - 16 * u * v + 240 * u ^ 2 * v + 256 * u ^ 3 * v ^ 2) = 16 * u * v - 240 * u ^ 2 * v - 512 * u ^ 3 * v ^ 2 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dUb : Db (1 - 16 * u * v + 240 * u ^ 2 * v + 256 * u ^ 3 * v ^ 2) = -240 * u ^ 2 * v - 256 * u ^ 3 * v ^ 2 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dn : Da (15 * u ^ 2 * v + 32 * u ^ 3 * v ^ 2 - 256 * u ^ 4 * v ^ 3) = -15 * u ^ 2 * v - 64 * u ^ 3 * v ^ 2 + 768 * u ^ 4 * v ^ 3 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dm : Db (u ^ 2 * v - 12 * u ^ 3 * v ^ 2) = -u ^ 2 * v + 12 * u ^ 3 * v ^ 2 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dW16 := der_inv Da _ _ h16
  rw [dU16] at dW16
  have dWa := der_inv Da _ _ hW
  rw [dUa] at dWa
  have dWb := der_inv Db _ _ hW
  rw [dUb] at dWb
  have dG : Da (-5880 * ((15 * u ^ 2 * v + 32 * u ^ 3 * v ^ 2 - 256 * u ^ 4 * v ^ 3) * W * W16)) =
      -5880 * ((-15 * u ^ 2 * v - 64 * u ^ 3 * v ^ 2 + 768 * u ^ 4 * v ^ 3) * W * W16 - (15 * u ^ 2 * v + 32 * u ^ 3 * v ^ 2 - 256 * u ^ 4 * v ^ 3) * (W ^ 2 * (16 * u * v - 240 * u ^ 2 * v - 512 * u ^ 3 * v ^ 2)) * W16 -
        (15 * u ^ 2 * v + 32 * u ^ 3 * v ^ 2 - 256 * u ^ 4 * v ^ 3) * W * (W16 ^ 2 * (16 * u * v))) := by
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, dn, dWa, dW16]
    simp only [map_neg, der_ofNat, smul_eq_mul, mul_zero, add_zero, neg_zero]
    ring
  have dH : Db (-94080 * ((u ^ 2 * v - 12 * u ^ 3 * v ^ 2) * W)) =
      -94080 * ((-u ^ 2 * v + 12 * u ^ 3 * v ^ 2) * W - (u ^ 2 * v - 12 * u ^ 3 * v ^ 2) * (W ^ 2 * (-240 * u ^ 2 * v - 256 * u ^ 3 * v ^ 2))) := by
    rw [Derivation.leibniz, Derivation.leibniz, dm, dWb]
    simp only [map_neg, der_ofNat, smul_eq_mul, mul_zero, add_zero, neg_zero]
    ring
  have key := unit_combo (1 - 16 * u * v + 240 * u ^ 2 * v + 256 * u ^ 3 * v ^ 2) (1 - 16 * u * v) W W16
    (-88200 * u ^ 2 * v + 4374720 * u ^ 3 * v ^ 2 - 22202880 * u ^ 4 * v ^ 3 - 1641131520 * u ^ 5 * v ^ 3 - 433520640 * u ^ 5 * v ^ 4 + 9441116160 * u ^ 6 * v ^ 4 + 2023096320 * u ^ 6 * v ^ 5 + 278512926720 * u ^ 7 * v ^ 5 - 1359520727040 * u ^ 8 * v ^ 6)
    (-2822400 * u ^ 3 * v ^ 2 + 42336000 * u ^ 4 * v ^ 2 + 73006080 * u ^ 4 * v ^ 3 + 1207987200 * u ^ 5 * v ^ 3 - 325140480 * u ^ 5 * v ^ 4 - 33191424000 * u ^ 6 * v ^ 3 - 54695854080 * u ^ 6 * v ^ 4 - 2504785920 * u ^ 6 * v ^ 5 + 787743129600 * u ^ 7 * v ^ 4 + 302886420480 * u ^ 7 * v ^ 5 + 9248440320 * u ^ 7 * v ^ 6 - 1992075509760 * u ^ 8 * v ^ 5 + 1905178705920 * u ^ 8 * v ^ 6 - 37613406781440 * u ^ 9 * v ^ 6 - 7546727301120 * u ^ 9 * v ^ 7 + 45921589002240 * u ^ 10 * v ^ 7 + 232024870748160 * u ^ 11 * v ^ 8)
    (-2822400 * u ^ 3 * v ^ 2 + 73006080 * u ^ 4 * v ^ 3 + 2212761600 * u ^ 5 * v ^ 3 - 325140480 * u ^ 5 * v ^ 4 - 57236766720 * u ^ 6 * v ^ 4 - 2504785920 * u ^ 6 * v ^ 5 + 254910136320 * u ^ 7 * v ^ 5 + 9248440320 * u ^ 7 * v ^ 6 + 1963752161280 * u ^ 8 * v ^ 6 - 7250777210880 * u ^ 9 * v ^ 7)
    (-94080 * u ^ 2 * v ^ 2 + 6397440 * u ^ 3 * v ^ 2 + 1128960 * u ^ 3 * v ^ 3 - 63504000 * u ^ 4 * v ^ 2 - 76769280 * u ^ 4 * v ^ 3 - 1745748480 * u ^ 5 * v ^ 3 + 33191424000 * u ^ 6 * v ^ 3 + 30093557760 * u ^ 6 * v ^ 4 - 398297088000 * u ^ 7 * v ^ 4)
    (45158400 * u ^ 4 * v ^ 3 - 1535385600 * u ^ 5 * v ^ 3 - 493731840 * u ^ 5 * v ^ 4 + 10160640000 * u ^ 6 * v ^ 3 - 18617303040 * u ^ 6 * v ^ 4 - 578027520 * u ^ 6 * v ^ 5 + 1092652646400 * u ^ 7 * v ^ 4 + 406738698240 * u ^ 7 * v ^ 5 - 7965941760000 * u ^ 8 * v ^ 4 - 13290972119040 * u ^ 8 * v ^ 5 + 453173575680 * u ^ 8 * v ^ 6 + 87094296576000 * u ^ 9 * v ^ 5 - 15407901573120 * u ^ 9 * v ^ 6 + 101964054528000 * u ^ 10 * v ^ 6)
    (-88200 * u ^ 2 * v - 94080 * u ^ 2 * v ^ 2 + 5127360 * u ^ 3 * v ^ 2 + 2634240 * u ^ 3 * v ^ 3 - 77898240 * u ^ 4 * v ^ 3 - 18063360 * u ^ 4 * v ^ 4 + 295034880 * u ^ 5 * v ^ 4) hW h16 (by ring)
  unfold Lop
  rw [dG, dH]
  linear_combination key

lemma piece5 {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W16 W : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (h16 : (1 - 16 * u * v) * W16 = 1) (hW : (1 + 12 * v - 236 * u * v - 192 * u * v ^ 2 + 5824 * u ^ 2 * v ^ 2) * W = 1) :
    Lop Da Db u v (-7 * ((1 - 144 * u * v + 1536 * u ^ 2 * v ^ 2 + 229376 * u ^ 3 * v ^ 3) * W * W16)) (84 * ((1 - 124 * u * v + 1344 * u ^ 2 * v ^ 2) * W)) =
      (7 - 980 * u * v + 7924 * u ^ 2 * v + 23296 * u ^ 2 * v ^ 2 - 222208 * u ^ 3 * v ^ 2 - 150528 * u ^ 3 * v ^ 3 + 3132416 * u ^ 4 * v ^ 3 - 25690112 * u ^ 5 * v ^ 4) * W16 ^ 2 := by
  have dU16 : Da (1 - 16 * u * v) = 16 * u * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dUa : Da (1 + 12 * v - 236 * u * v - 192 * u * v ^ 2 + 5824 * u ^ 2 * v ^ 2) = -12 * v + 236 * u * v + 384 * u * v ^ 2 - 11648 * u ^ 2 * v ^ 2 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dUb : Db (1 + 12 * v - 236 * u * v - 192 * u * v ^ 2 + 5824 * u ^ 2 * v ^ 2) = 12 * v - 192 * u * v ^ 2 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dn : Da (1 - 144 * u * v + 1536 * u ^ 2 * v ^ 2 + 229376 * u ^ 3 * v ^ 3) = 144 * u * v - 3072 * u ^ 2 * v ^ 2 - 688128 * u ^ 3 * v ^ 3 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dm : Db (1 - 124 * u * v + 1344 * u ^ 2 * v ^ 2) = 0 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dW16 := der_inv Da _ _ h16
  rw [dU16] at dW16
  have dWa := der_inv Da _ _ hW
  rw [dUa] at dWa
  have dWb := der_inv Db _ _ hW
  rw [dUb] at dWb
  have dG : Da (-7 * ((1 - 144 * u * v + 1536 * u ^ 2 * v ^ 2 + 229376 * u ^ 3 * v ^ 3) * W * W16)) =
      -7 * ((144 * u * v - 3072 * u ^ 2 * v ^ 2 - 688128 * u ^ 3 * v ^ 3) * W * W16 - (1 - 144 * u * v + 1536 * u ^ 2 * v ^ 2 + 229376 * u ^ 3 * v ^ 3) * (W ^ 2 * (-12 * v + 236 * u * v + 384 * u * v ^ 2 - 11648 * u ^ 2 * v ^ 2)) * W16 -
        (1 - 144 * u * v + 1536 * u ^ 2 * v ^ 2 + 229376 * u ^ 3 * v ^ 3) * W * (W16 ^ 2 * (16 * u * v))) := by
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, dn, dWa, dW16]
    simp only [map_neg, der_ofNat, smul_eq_mul, mul_zero, add_zero, neg_zero]
    ring
  have dH : Db (84 * ((1 - 124 * u * v + 1344 * u ^ 2 * v ^ 2) * W)) =
      84 * ((0) * W - (1 - 124 * u * v + 1344 * u ^ 2 * v ^ 2) * (W ^ 2 * (12 * v - 192 * u * v ^ 2))) := by
    rw [Derivation.leibniz, Derivation.leibniz, dm, dWb]
    simp only [map_neg, der_ofNat, smul_eq_mul, mul_zero, add_zero, neg_zero]
    ring
  have key := unit_combo (1 + 12 * v - 236 * u * v - 192 * u * v ^ 2 + 5824 * u ^ 2 * v ^ 2) (1 - 16 * u * v) W W16
    (7 + 1008 * u * v - 10976 * u ^ 2 * v - 90048 * u ^ 2 * v ^ 2 + 153664 * u ^ 3 * v ^ 2 - 6243328 * u ^ 3 * v ^ 3 + 38986752 * u ^ 4 * v ^ 3 + 259424256 * u ^ 4 * v ^ 4 + 4023713792 * u ^ 5 * v ^ 4 - 2157969408 * u ^ 5 * v ^ 5 - 169760260096 * u ^ 6 * v ^ 5 + 1450155442176 * u ^ 7 * v ^ 6)
    (168 * v - 3304 * u * v - 34272 * u * v ^ 2 + 599648 * u ^ 2 * v ^ 2 + 1892352 * u ^ 2 * v ^ 3 + 2590336 * u ^ 3 * v ^ 2 - 20210176 * u ^ 3 * v ^ 3 - 4300800 * u ^ 3 * v ^ 4 - 573386240 * u ^ 4 * v ^ 3 - 1068720128 * u ^ 4 * v ^ 4 - 1882718208 * u ^ 4 * v ^ 5 + 36910268416 * u ^ 5 * v ^ 4 + 49500258304 * u ^ 5 * v ^ 5 + 40340815872 * u ^ 5 * v ^ 6 - 325268930560 * u ^ 6 * v ^ 5 + 331299684352 * u ^ 6 * v ^ 6 - 236760072192 * u ^ 6 * v ^ 7 - 36164689985536 * u ^ 7 * v ^ 6 - 24445477453824 * u ^ 7 * v ^ 7 + 897485090324480 * u ^ 8 * v ^ 7 + 185619896598528 * u ^ 8 * v ^ 8 - 5630470196822016 * u ^ 9 * v ^ 8)
    (-224 * u * v + 38528 * u ^ 2 * v ^ 2 + 175616 * u ^ 3 * v ^ 2 - 1290240 * u ^ 3 * v ^ 3 - 30205952 * u ^ 4 * v ^ 3 - 35553280 * u ^ 4 * v ^ 4 + 1011548160 * u ^ 5 * v ^ 4 + 1372585984 * u ^ 5 * v ^ 5 + 27873771520 * u ^ 6 * v ^ 5 - 9865003008 * u ^ 6 * v ^ 6 - 1076107411456 * u ^ 7 * v ^ 6 + 7734162358272 * u ^ 8 * v ^ 7)
    (-84 * v + 10416 * u * v ^ 2 + 18900 * u ^ 2 * v + 131712 * u ^ 2 * v ^ 2 - 112896 * u ^ 2 * v ^ 3 - 4582704 * u ^ 3 * v ^ 2 - 16332288 * u ^ 3 * v ^ 3 + 303050496 * u ^ 4 * v ^ 3 + 177020928 * u ^ 4 * v ^ 4 - 3009355776 * u ^ 5 * v ^ 4)
    (2016 * v ^ 2 - 68544 * u * v ^ 2 - 282240 * u * v ^ 3 + 453600 * u ^ 2 * v ^ 2 + 8015616 * u ^ 2 * v ^ 3 + 6709248 * u ^ 2 * v ^ 4 - 9765504 * u ^ 3 * v ^ 3 - 6838272 * u ^ 3 * v ^ 4 - 355622400 * u ^ 4 * v ^ 3 - 43352064 * u ^ 3 * v ^ 5 - 6013808640 * u ^ 4 * v ^ 4 - 3786080256 * u ^ 4 * v ^ 5 + 49787136000 * u ^ 5 * v ^ 4 + 169087500288 * u ^ 5 * v ^ 5 + 33988018176 * u ^ 5 * v ^ 6 - 1183511347200 * u ^ 6 * v ^ 5 - 1155592617984 * u ^ 6 * v ^ 6 + 7647304089600 * u ^ 7 * v ^ 6)
    (7 - 980 * u * v + 7924 * u ^ 2 * v + 23296 * u ^ 2 * v ^ 2 - 222208 * u ^ 3 * v ^ 2 - 150528 * u ^ 3 * v ^ 3 + 3132416 * u ^ 4 * v ^ 3 - 25690112 * u ^ 5 * v ^ 4) hW h16 (by ring)
  unfold Lop
  rw [dG, dH]
  linear_combination key

lemma pieceG {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W16 W : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (h16 : (1 - 16 * u * v) * W16 = 1) (hW : (1 - 25 * u - 16 * u * v + 336 * u ^ 2 * v) * W = 1) :
    Lop Da Db u v (24640 * ((5 * u ^ 2 * v - 112 * u ^ 3 * v ^ 2) * W * W16)) (-1540 * ((5 * u - 112 * u ^ 2 * v) * W)) =
      (-7700 * u * v + 69300 * u ^ 2 * v + 295680 * u ^ 2 * v ^ 2 - 6702080 * u ^ 3 * v ^ 2 - 2759680 * u ^ 3 * v ^ 3 + 122608640 * u ^ 4 * v ^ 3 - 529858560 * u ^ 5 * v ^ 4) * W16 ^ 2 := by
  have dU16 : Da (1 - 16 * u * v) = 16 * u * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dUa : Da (1 - 25 * u - 16 * u * v + 336 * u ^ 2 * v) = 16 * u * v - 336 * u ^ 2 * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dUb : Db (1 - 25 * u - 16 * u * v + 336 * u ^ 2 * v) = 25 * u - 336 * u ^ 2 * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dn : Da (5 * u ^ 2 * v - 112 * u ^ 3 * v ^ 2) = -5 * u ^ 2 * v + 224 * u ^ 3 * v ^ 2 := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dm : Db (5 * u - 112 * u ^ 2 * v) = -5 * u + 112 * u ^ 2 * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, hbu, hbv, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dW16 := der_inv Da _ _ h16
  rw [dU16] at dW16
  have dWa := der_inv Da _ _ hW
  rw [dUa] at dWa
  have dWb := der_inv Db _ _ hW
  rw [dUb] at dWb
  have dG : Da (24640 * ((5 * u ^ 2 * v - 112 * u ^ 3 * v ^ 2) * W * W16)) =
      24640 * ((-5 * u ^ 2 * v + 224 * u ^ 3 * v ^ 2) * W * W16 - (5 * u ^ 2 * v - 112 * u ^ 3 * v ^ 2) * (W ^ 2 * (16 * u * v - 336 * u ^ 2 * v)) * W16 -
        (5 * u ^ 2 * v - 112 * u ^ 3 * v ^ 2) * W * (W16 ^ 2 * (16 * u * v))) := by
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, dn, dWa, dW16]
    simp only [map_neg, der_ofNat, smul_eq_mul, mul_zero, add_zero, neg_zero]
    ring
  have dH : Db (-1540 * ((5 * u - 112 * u ^ 2 * v) * W)) =
      -1540 * ((-5 * u + 112 * u ^ 2 * v) * W - (5 * u - 112 * u ^ 2 * v) * (W ^ 2 * (25 * u - 336 * u ^ 2 * v))) := by
    rw [Derivation.leibniz, Derivation.leibniz, dm, dWb]
    simp only [map_neg, der_ofNat, smul_eq_mul, mul_zero, add_zero, neg_zero]
    ring
  have key := unit_combo (1 - 25 * u - 16 * u * v + 336 * u ^ 2 * v) (1 - 16 * u * v) W W16
    (123200 * u ^ 2 * v - 15178240 * u ^ 3 * v ^ 2 + 380047360 * u ^ 4 * v ^ 3 + 7031664640 * u ^ 5 * v ^ 3 - 2649292800 * u ^ 5 * v ^ 4 - 218831585280 * u ^ 6 * v ^ 4 + 1661636444160 * u ^ 7 * v ^ 5)
    (3942400 * u ^ 3 * v ^ 2 - 82790400 * u ^ 4 * v ^ 2 - 198696960 * u ^ 4 * v ^ 3 + 1081794560 * u ^ 5 * v ^ 3 + 3229614080 * u ^ 5 * v ^ 4 + 64907673600 * u ^ 6 * v ^ 3 + 87956520960 * u ^ 6 * v ^ 4 - 16955473920 * u ^ 6 * v ^ 5 - 3271346749440 * u ^ 7 * v ^ 4 - 2175952486400 * u ^ 7 * v ^ 5 + 53172366213120 * u ^ 8 * v ^ 5 + 13293091553280 * u ^ 8 * v ^ 6 - 279154922618880 * u ^ 9 * v ^ 6)
    (3942400 * u ^ 3 * v ^ 2 - 198696960 * u ^ 4 * v ^ 3 - 3090841600 * u ^ 5 * v ^ 3 + 3229614080 * u ^ 5 * v ^ 4 + 155778416640 * u ^ 6 * v ^ 4 - 16955473920 * u ^ 6 * v ^ 5 - 2532017438720 * u ^ 7 * v ^ 5 + 13293091553280 * u ^ 8 * v ^ 6)
    (-7700 * u * v + 523600 * u ^ 2 * v + 172480 * u ^ 2 * v ^ 2 - 5197500 * u ^ 3 * v - 11728640 * u ^ 3 * v ^ 2 - 88827200 * u ^ 4 * v ^ 2 + 2716560000 * u ^ 5 * v ^ 2 + 4597626880 * u ^ 5 * v ^ 3 - 60850944000 * u ^ 6 * v ^ 3)
    (-385000 * u ^ 2 * v + 13090000 * u ^ 3 * v + 13798400 * u ^ 3 * v ^ 2 - 86625000 * u ^ 4 * v - 167305600 * u ^ 4 * v ^ 2 - 115906560 * u ^ 4 * v ^ 3 - 7157920000 * u ^ 5 * v ^ 2 - 6877122560 * u ^ 5 * v ^ 3 + 67914000000 * u ^ 6 * v ^ 2 + 341731174400 * u ^ 6 * v ^ 3 + 90870743040 * u ^ 6 * v ^ 4 - 2434037760000 * u ^ 7 * v ^ 3 - 3089605263360 * u ^ 7 * v ^ 4 + 20445917184000 * u ^ 8 * v ^ 4)
    (-7700 * u * v + 69300 * u ^ 2 * v + 295680 * u ^ 2 * v ^ 2 - 6702080 * u ^ 3 * v ^ 2 - 2759680 * u ^ 3 * v ^ 3 + 122608640 * u ^ 4 * v ^ 3 - 529858560 * u ^ 5 * v ^ 4) hW h16 (by ring)
  unfold Lop
  rw [dG, dH]
  linear_combination key

lemma piece0 {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W16 : R)
    (hau : Da u = 0) (hav : Da v = -v) (h16 : (1 - 16 * u * v) * W16 = 1) :
    Lop Da Db u v (7 * ((1 - 840 * u * v) * W16)) 0 =
      W16 * (-7 - 5880 * u * v + 10976 * u ^ 2 * v + 330624 * u ^ 2 * v ^ 2 - 153664 * u ^ 3 * v ^ 2 - 3386880 * u ^ 3 * v ^ 3 - 129077760 * u ^ 4 * v ^ 3 + 1770209280 * u ^ 5 * v ^ 4) + W16 ^ 2 * (224 * u * v - 194432 * u ^ 2 * v ^ 2 - 175616 * u ^ 3 * v ^ 2 + 5311488 * u ^ 3 * v ^ 3 + 152434688 * u ^ 4 * v ^ 3 - 36126720 * u ^ 4 * v ^ 4 - 4164206592 * u ^ 5 * v ^ 4 + 28323348480 * u ^ 6 * v ^ 5) := by
  have dU16 : Da (1 - 16 * u * v) = 16 * u * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dn : Da (1 - 840 * u * v) = 840 * u * v := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, hau, hav, der_ofNat,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, smul_zero, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    ring
  have dW16 := der_inv Da _ _ h16
  rw [dU16] at dW16
  have dG : Da (7 * ((1 - 840 * u * v) * W16)) =
      7 * ((840 * u * v) * W16 - (1 - 840 * u * v) * (W16 ^ 2 * (16 * u * v))) := by
    rw [Derivation.leibniz, Derivation.leibniz, dn, dW16]
    simp only [der_ofNat, smul_eq_mul, mul_zero, add_zero]
    ring
  unfold Lop
  rw [dG, map_zero]
  ring

/-- The two components of the certificate (four times the rational one). -/
def certG {R : Type*} [CommRing R] (u v W16 W3 W5 WG : R) : R :=
  7 * ((1 - 840 * u * v) * W16) + -5880 * ((15 * u ^ 2 * v + 32 * u ^ 3 * v ^ 2 - 256 * u ^ 4 * v ^ 3) * W3 * W16) +
    -7 * ((1 - 144 * u * v + 1536 * u ^ 2 * v ^ 2 + 229376 * u ^ 3 * v ^ 3) * W5 * W16) + 24640 * ((5 * u ^ 2 * v - 112 * u ^ 3 * v ^ 2) * WG * W16)

def certH {R : Type*} [CommRing R] (u v W3 W5 WG : R) : R :=
  0 + -94080 * ((u ^ 2 * v - 12 * u ^ 3 * v ^ 2) * W3) + 84 * ((1 - 124 * u * v + 1344 * u ^ 2 * v ^ 2) * W5) + -1540 * ((5 * u - 112 * u ^ 2 * v) * WG)

theorem cert {R : Type*} [CommRing R] [Algebra ℤ R] (Da Db : Derivation ℤ R R) (u v W16 W3 W5 WG : R)
    (hau : Da u = 0) (hav : Da v = -v) (hbu : Db u = -u) (hbv : Db v = v)
    (h16 : (1 - 16 * u * v) * W16 = 1) (h3 : (1 - 16 * u * v + 240 * u ^ 2 * v + 256 * u ^ 3 * v ^ 2) * W3 = 1)
    (h5 : (1 + 12 * v - 236 * u * v - 192 * u * v ^ 2 + 5824 * u ^ 2 * v ^ 2) * W5 = 1) (hG : (1 - 25 * u - 16 * u * v + 336 * u ^ 2 * v) * WG = 1) :
    Lop Da Db u v (certG u v W16 W3 W5 WG) (certH u v W3 W5 WG) =
      2936 * (u * v) * (1 - 784 * u ^ 2 * v) - 17160 * (u * v) := by
  unfold certG certH
  rw [Lop_add, Lop_add, Lop_add, piece0 Da Db u v W16 hau hav h16,
    piece3 Da Db u v W16 W3 hau hav hbu hbv h16 h3, piece5 Da Db u v W16 W5 hau hav hbu hbv h16 h5,
    pieceG Da Db u v W16 WG hau hav hbu hbv h16 hG]
  have key := unit_combo1 (1 - 16 * u * v) W16
    ((-88200 * u ^ 2 * v - 94080 * u ^ 2 * v ^ 2 + 5127360 * u ^ 3 * v ^ 2 + 2634240 * u ^ 3 * v ^ 3 - 77898240 * u ^ 4 * v ^ 3 - 18063360 * u ^ 4 * v ^ 4 + 295034880 * u ^ 5 * v ^ 4) + (7 - 980 * u * v + 7924 * u ^ 2 * v + 23296 * u ^ 2 * v ^ 2 - 222208 * u ^ 3 * v ^ 2 - 150528 * u ^ 3 * v ^ 3 + 3132416 * u ^ 4 * v ^ 3 - 25690112 * u ^ 5 * v ^ 4) + (-7700 * u * v + 69300 * u ^ 2 * v + 295680 * u ^ 2 * v ^ 2 - 6702080 * u ^ 3 * v ^ 2 - 2759680 * u ^ 3 * v ^ 3 + 122608640 * u ^ 4 * v ^ 3 - 529858560 * u ^ 5 * v ^ 4) + (224 * u * v - 194432 * u ^ 2 * v ^ 2 - 175616 * u ^ 3 * v ^ 2 + 5311488 * u ^ 3 * v ^ 3 + 152434688 * u ^ 4 * v ^ 3 - 36126720 * u ^ 4 * v ^ 4 - 4164206592 * u ^ 5 * v ^ 4 + 28323348480 * u ^ 6 * v ^ 5))
    (-7 - 5880 * u * v + 10976 * u ^ 2 * v + 330624 * u ^ 2 * v ^ 2 - 153664 * u ^ 3 * v ^ 2 - 3386880 * u ^ 3 * v ^ 3 - 129077760 * u ^ 4 * v ^ 3 + 1770209280 * u ^ 5 * v ^ 4)
    (2936 * (u * v) * (1 - 784 * u ^ 2 * v) - 17160 * (u * v)) h16 (by ring)
  linear_combination key

end

section

open OMA.S_oeis_a336981 MvPowerSeries

-- Power series in two variables u = X 0, v = X 1 over the integers.

/-- The exponent of the monomial u^m v^k. -/
noncomputable def idx (m k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k

lemma idx_zero (m k : ℕ) : idx m k 0 = m := by simp [idx]

lemma idx_one (m k : ℕ) : idx m k 1 = k := by simp [idx]

lemma idx_eta (d : Fin 2 →₀ ℕ) : idx (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact idx_zero _ _
  · exact idx_one _ _

lemma idx_succ_left (m k : ℕ) : idx (m + 1) k = Finsupp.single 0 1 + idx m k := by
  ext i
  fin_cases i <;> simp [idx] <;> omega

lemma idx_succ_right (m k : ℕ) : idx m (k + 1) = Finsupp.single 1 1 + idx m k := by
  ext i
  fin_cases i <;> simp [idx] <;> omega

lemma coeff_u_mul_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx (m + 1) k) ((X 0 : MvPowerSeries (Fin 2) ℤ) * f) = coeff (idx m k) f := by
  rw [X_def, idx_succ_left, coeff_add_monomial_mul, one_mul]

lemma coeff_v_mul_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m (k + 1)) ((X 1 : MvPowerSeries (Fin 2) ℤ) * f) = coeff (idx m k) f := by
  rw [X_def, idx_succ_right, coeff_add_monomial_mul, one_mul]

lemma coeff_u_mul_zero (k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx 0 k) ((X 0 : MvPowerSeries (Fin 2) ℤ) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 0
  simp [idx] at h0

lemma coeff_v_mul_zero (m : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m 0) ((X 1 : MvPowerSeries (Fin 2) ℤ) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 1
  simp [idx] at h0

lemma coeff_X_mul_pderiv (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d ((X i : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ i f) = (d i : ℤ) * coeff d f := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, one_mul]
    have h1 : 1 ≤ d i := by simpa using h i
    have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le h
    rw [e]
    have e2 : (((d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℤ) + 1 = (d i : ℤ) := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [e2]
    ring
  · have h1 : d i = 0 := by
      by_contra hne
      apply h
      intro j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [h1]
    simp

/-- theta_a = a d/da, which is -v d/dv in the variables u = 1/b, v = b/a. -/
noncomputable def Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
  -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1)

/-- theta_b = b d/db, which is v d/dv - u d/du. -/
noncomputable def Db : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
  (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 - (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0

lemma Da_apply (f : MvPowerSeries (Fin 2) ℤ) :
    Da f = -((X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 f) := by
  rfl

lemma Db_apply (f : MvPowerSeries (Fin 2) ℤ) :
    Db f = (X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 f -
      (X 0 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 0 f := by
  rfl

lemma Da_u : Da (X 0 : MvPowerSeries (Fin 2) ℤ) = 0 := by
  rw [Da_apply, pderiv_X_of_ne (by decide), mul_zero, neg_zero]

lemma Da_v : Da (X 1 : MvPowerSeries (Fin 2) ℤ) = -X 1 := by
  rw [Da_apply, pderiv_X_self, mul_one]

lemma Db_u : Db (X 0 : MvPowerSeries (Fin 2) ℤ) = -X 0 := by
  rw [Db_apply, pderiv_X_of_ne (by decide), pderiv_X_self, mul_zero, mul_one, zero_sub]

lemma Db_v : Db (X 1 : MvPowerSeries (Fin 2) ℤ) = X 1 := by
  rw [Db_apply, pderiv_X_self, pderiv_X_of_ne (by decide), mul_zero, mul_one, sub_zero]

lemma coeff_Da (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m k) (Da f) = -(k : ℤ) * coeff (idx m k) f := by
  rw [Da_apply, map_neg, coeff_X_mul_pderiv, idx_one]
  ring

lemma coeff_Db (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (idx m k) (Db f) = ((k : ℤ) - m) * coeff (idx m k) f := by
  rw [Db_apply, map_sub, coeff_X_mul_pderiv, coeff_X_mul_pderiv, idx_one, idx_zero]
  ring

/-- The generating series xi = sum X_p Y_q u^(p+q) v^p of the moments a^(-p) b^(-q). -/
noncomputable def xi : MvPowerSeries (Fin 2) ℤ :=
  fun d => if d 1 ≤ d 0 then T (d 1) 14 1 * T (d 0 - d 1) 17 16 else 0

lemma coeff_xi (m k : ℕ) :
    coeff (idx m k) xi = if k ≤ m then T k 14 1 * T (m - k) 17 16 else 0 := by
  rw [coeff_apply]
  simp only [xi, idx_zero, idx_one]

lemma coeff_ofNat_mul (d : Fin 2 →₀ ℕ) (n : ℕ) [n.AtLeastTwo] (F : MvPowerSeries (Fin 2) ℤ) :
    coeff d ((OfNat.ofNat n : MvPowerSeries (Fin 2) ℤ) * F) = (OfNat.ofNat n : ℤ) * coeff d F := by
  have e : (OfNat.ofNat n : MvPowerSeries (Fin 2) ℤ) = C (OfNat.ofNat n : ℤ) := (map_ofNat C n).symm
  rw [e, coeff_C_mul]

/-- From the recurrence of X_k = T_k(14,1): theta_a (q1 xi) = (14 uv - 192 (uv)^2) xi. -/
lemma pde_a : Da ((1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * xi) =
    (14 * (X 0 * X 1) - 192 * (X 0 * X 1) ^ 2) * xi := by
  have e1 : (1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * xi =
      xi - 28 * (X 0 * (X 1 * xi)) + 192 * (X 0 * (X 1 * (X 0 * (X 1 * xi)))) := by ring
  have e2 : (14 * (X 0 * X 1) - 192 * (X 0 * X 1) ^ 2) * xi =
      14 * (X 0 * (X 1 * xi)) - 192 * (X 0 * (X 1 * (X 0 * (X 1 * xi)))) := by ring
  rw [e1, e2]
  ext d
  rw [← idx_eta d]
  generalize d 0 = m
  generalize d 1 = k
  rw [coeff_Da]
  simp only [map_sub, map_add]
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
  rcases k with _ | _ | k
  · simp [coeff_v_mul_zero, coeff_u_mul_zero]
    rcases m with _ | m
    · simp [coeff_u_mul_zero]
    · simp [coeff_u_mul_succ, coeff_v_mul_zero]
  · rcases m with _ | m
    · simp [coeff_u_mul_zero, coeff_xi]
    · rw [coeff_u_mul_succ, coeff_v_mul_succ, coeff_xi, coeff_xi]
      rcases m with _ | m
      · simp [coeff_u_mul_zero, T_zero, T_one]
        ring
      · simp [coeff_u_mul_succ, coeff_v_mul_zero, T_zero, T_one]
        ring
  · rcases m with _ | _ | m
    · simp [coeff_u_mul_zero, coeff_xi]
    · simp [coeff_u_mul_succ, coeff_v_mul_succ, coeff_u_mul_zero, coeff_xi]
    · simp only [coeff_u_mul_succ, coeff_v_mul_succ, coeff_xi]
      have hr := T_rec3 14 1 k
      by_cases hkm : k ≤ m
      · have e3 : m + 1 + 1 - (k + 1 + 1) = m - k := by omega
        have e4 : m + 1 - (k + 1) = m - k := by omega
        rw [if_pos (by omega), if_pos (by omega), if_pos hkm, e3, e4]
        push_cast
        linear_combination (-(T (m - k) 17 16)) * hr
      · rw [if_neg (by omega), if_neg (by omega), if_neg hkm]
        ring

/-- From the recurrence of Y_k = T_k(17,16): theta_b (q2 xi) = (17 u - 225 u^2) xi. -/
lemma pde_b : Db ((1 - 34 * X 0 + 225 * X 0 ^ 2) * xi) = (17 * X 0 - 225 * X 0 ^ 2) * xi := by
  have e1 : (1 - 34 * X 0 + 225 * X 0 ^ 2) * xi =
      xi - 34 * (X 0 * xi) + 225 * (X 0 * (X 0 * xi)) := by ring
  have e2 : (17 * X 0 - 225 * X 0 ^ 2) * xi = 17 * (X 0 * xi) - 225 * (X 0 * (X 0 * xi)) := by ring
  rw [e1, e2]
  ext d
  rw [← idx_eta d]
  generalize d 0 = m
  generalize d 1 = k
  rw [coeff_Db]
  simp only [map_sub, map_add]
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
  rcases m with _ | _ | m
  · simp [coeff_u_mul_zero, coeff_xi]
    intro hk
    subst hk
    simp
  · rw [coeff_u_mul_succ, coeff_u_mul_succ, coeff_u_mul_zero, coeff_xi, coeff_xi]
    rcases k with _ | _ | k
    · simp [T_zero, T_one]
    · simp
    · simp
  · rw [coeff_u_mul_succ, coeff_u_mul_succ, coeff_u_mul_succ, coeff_xi, coeff_xi, coeff_xi]
    by_cases hkm : k ≤ m
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hr := T_rec3 17 16 j
      have e3 : k + j + 1 + 1 - k = j + 2 := by omega
      have e4 : k + j + 1 - k = j + 1 := by omega
      have e5 : k + j - k = j := by omega
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), e3, e4, e5]
      push_cast
      linear_combination (-(T k 14 1)) * hr
    · by_cases hk1 : k = m + 1
      · subst hk1
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        have e3 : m + 1 + 1 - (m + 1) = 1 := by omega
        have e4 : m + 1 - (m + 1) = 0 := by omega
        rw [e3, e4, T_zero, T_one]
        push_cast
        ring
      · by_cases hk2 : k = m + 2
        · subst hk2
          rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
          push_cast
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring

/-- Integration by parts in a: the coefficient of v^(n+1) vanishes. -/
lemma ibp_a (G : MvPowerSeries (Fin 2) ℤ) (n m : ℕ) :
    coeff (idx m (n + 1)) (((1 - 14 * (X 0 * X 1)) * G +
      (1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) * xi) = 0 := by
  have key : ((1 - 14 * (X 0 * X 1)) * G +
      (1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) * xi =
      C ((n : ℤ) + 1) * (G * ((1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * xi)) +
        Da (G * ((1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * xi)) := by
    rw [Derivation.leibniz, pde_a, map_add, map_one]
    simp only [smul_eq_mul]
    ring
  rw [key, map_add, coeff_Da, coeff_C_mul]
  push_cast
  ring

/-- Integration by parts in b: the coefficient of u^(k+n+1) v^k vanishes. -/
lemma ibp_b (H : MvPowerSeries (Fin 2) ℤ) (n k : ℕ) :
    coeff (idx (k + n + 1) k) (((1 - 17 * X 0) * H +
      (1 - 34 * X 0 + 225 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) * xi) = 0 := by
  have key : ((1 - 17 * X 0) * H + (1 - 34 * X 0 + 225 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) * xi =
      C ((n : ℤ) + 1) * (H * ((1 - 34 * X 0 + 225 * X 0 ^ 2) * xi)) +
        Db (H * ((1 - 34 * X 0 + 225 * X 0 ^ 2) * xi)) := by
    rw [Derivation.leibniz, pde_b, map_add, map_one]
    simp only [smul_eq_mul]
    ring
  rw [key, map_add, coeff_Db, coeff_C_mul]
  push_cast
  ring

end

section

open OMA.S_oeis_a336981 MvPowerSeries

lemma exists_inv_of_const (U : MvPowerSeries (Fin 2) ℤ) (h : constantCoeff U = 1) :
    ∃ W : MvPowerSeries (Fin 2) ℤ, U * W = 1 := by
  have hu : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [h]; exact isUnit_one)
  exact hu.exists_right_inv

/-- Four times E, as a power series in u, v (it carries one factor uv more than E). -/
noncomputable def E4of (G H : MvPowerSeries (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ :=
  1468 * (X 0 * X 1) + ((1 - 14 * (X 0 * X 1)) * G +
    (1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * Da G +
    X 1 * ((1 - 17 * X 0) * H + (1 - 34 * X 0 + 225 * X 0 ^ 2) * Db H))

lemma rec4_core (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H =
      2936 * (X 0 * X 1) * (1 - 784 * X 0 ^ 2 * X 1) - 17160 * (X 0 * X 1)) (n : ℕ) :
    (2 * (n : ℤ) + 1) * coeff (idx (2 * n + 1) (n + 1)) (E4of G H * xi) =
      1568 * (n : ℤ) * coeff (idx (2 * n + 1) (n + 1)) (X 0 * (X 0 * (X 1 * (E4of G H * xi)))) +
        (17160 * (n : ℤ) + 1468) * (T n 14 1 * T n 17 16) := by
  have A := ibp_a G n (2 * n + 1)
  have B := ibp_b H n n
  rw [← two_mul] at B
  have key : C (2 * (n : ℤ) + 1) * E4of G H =
      ((1 - 14 * (X 0 * X 1)) * G +
        (1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) +
      X 1 * ((1 - 17 * X 0) * H + (1 - 34 * X 0 + 225 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) +
      C (1568 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * E4of G H))) +
      C (17160 * (n : ℤ) + 1468) * (X 0 * X 1) := by
    unfold E4of
    unfold Lop at hL
    simp only [map_add, map_mul, map_ofNat, map_one]
    linear_combination (-(C (n : ℤ))) * hL
  have h : coeff (idx (2 * n + 1) (n + 1)) (C (2 * (n : ℤ) + 1) * E4of G H * xi) =
      coeff (idx (2 * n + 1) (n + 1)) ((((1 - 14 * (X 0 * X 1)) * G +
        (1 - 12 * (X 0 * X 1)) * (1 - 16 * (X 0 * X 1)) * (C (n : ℤ) * G + Da G)) +
      X 1 * ((1 - 17 * X 0) * H + (1 - 34 * X 0 + 225 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) +
      C (1568 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * E4of G H))) +
      C (17160 * (n : ℤ) + 1468) * (X 0 * X 1)) * xi) := by
    rw [key]
  rw [add_mul, add_mul, add_mul, map_add (coeff (idx (2 * n + 1) (n + 1))),
    map_add (coeff (idx (2 * n + 1) (n + 1))), map_add (coeff (idx (2 * n + 1) (n + 1)))] at h
  have t1 : coeff (idx (2 * n + 1) (n + 1)) (C (2 * (n : ℤ) + 1) * E4of G H * xi) =
      (2 * (n : ℤ) + 1) * coeff (idx (2 * n + 1) (n + 1)) (E4of G H * xi) := by
    rw [mul_assoc, coeff_C_mul]
  have t2 : coeff (idx (2 * n + 1) (n + 1))
      (X 1 * ((1 - 17 * X 0) * H + (1 - 34 * X 0 + 225 * X 0 ^ 2) * (Db H + C (n : ℤ) * H)) * xi) = 0 := by
    rw [mul_assoc, coeff_v_mul_succ]
    exact B
  have t3 : coeff (idx (2 * n + 1) (n + 1))
      (C (1568 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * E4of G H))) * xi) =
      1568 * (n : ℤ) * coeff (idx (2 * n + 1) (n + 1)) (X 0 * (X 0 * (X 1 * (E4of G H * xi)))) := by
    rw [show C (1568 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * E4of G H))) * xi =
      C (1568 * (n : ℤ)) * (X 0 * (X 0 * (X 1 * (E4of G H * xi)))) by ring, coeff_C_mul]
  have t4 : coeff (idx (2 * n + 1) (n + 1)) (C (17160 * (n : ℤ) + 1468) * (X 0 * X 1) * xi) =
      (17160 * (n : ℤ) + 1468) * (T n 14 1 * T n 17 16) := by
    rw [show C (17160 * (n : ℤ) + 1468) * (X 0 * X 1) * xi =
      C (17160 * (n : ℤ) + 1468) * (X 0 * (X 1 * xi)) by ring, coeff_C_mul, coeff_u_mul_succ,
      coeff_v_mul_succ, coeff_xi, if_pos (by omega), show 2 * n - n = n by omega]
  rw [t1, A, t2, t3, t4] at h
  linarith

lemma rec4_zero (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H =
      2936 * (X 0 * X 1) * (1 - 784 * X 0 ^ 2 * X 1) - 17160 * (X 0 * X 1)) :
    coeff (idx 1 1) (E4of G H * xi) = 1468 := by
  have h := rec4_core G H hL 0
  rw [T_zero, T_zero] at h
  simpa using h

lemma rec4_succ (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H =
      2936 * (X 0 * X 1) * (1 - 784 * X 0 ^ 2 * X 1) - 17160 * (X 0 * X 1)) (j : ℕ) :
    (2 * (j : ℤ) + 3) * coeff (idx (2 * (j + 1) + 1) (j + 1 + 1)) (E4of G H * xi) =
      1568 * ((j : ℤ) + 1) * coeff (idx (2 * j + 1) (j + 1)) (E4of G H * xi) +
        (17160 * ((j : ℤ) + 1) + 1468) * (T (j + 1) 14 1 * T (j + 1) 17 16) := by
  have h := rec4_core G H hL (j + 1)
  have e : coeff (idx (2 * (j + 1) + 1) (j + 1 + 1)) (X 0 * (X 0 * (X 1 * (E4of G H * xi)))) =
      coeff (idx (2 * j + 1) (j + 1)) (E4of G H * xi) := by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, coeff_u_mul_succ, coeff_u_mul_succ,
      coeff_v_mul_succ]
  rw [e] at h
  push_cast at h
  linarith

lemma den_succ (n : ℕ) : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * Nat.centralBinom n := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.add_one_mul_choose_eq, Nat.choose_symm_half]
  exact Nat.mul_comm _ _

/-- The recursion of the sequence: (2n+1) a(n+1) = 1568 n a(n) + (4290n+367) T_n(14,1) T_n(17,16). -/
lemma a_rec (n : ℕ) : (2 * (n : ℚ) + 1) * a (n + 1) =
    1568 * (n : ℚ) * a n + (4290 * (n : ℚ) + 367) * ((T n 14 1 * T n 17 16 : ℤ) : ℚ) := by
  have hS : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), ((4290 * k + 367) * 3136 ^ (m + 1 - 1 - k) *
      ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) =
      3136 * (∑ k ∈ Finset.range m, ((4290 * k + 367) * 3136 ^ (m - 1 - k) *
        ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ)) +
      (4290 * m + 367) * ((2 * m).choose m : ℤ) * T m 14 1 * T m 17 16 := by
    intro m
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show m + 1 - 1 - k = (m - 1 - k) + 1 by omega, pow_succ]
      ring
    · rw [show m + 1 - 1 - m = 0 by omega, pow_zero]
      ring
  have ha : ∀ m : ℕ, a m = ((∑ k ∈ Finset.range m, ((4290 * k + 367) * 3136 ^ (m - 1 - k) *
      ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ) : ℤ) : ℚ) /
        ((m : ℚ) * ((2 * m - 1).choose (m - 1) : ℚ)) := by
    intro m
    rfl
  rcases n with _ | j
  · rw [ha 1, ha 0]
    simp [T_zero]
  · have hcb : (Nat.centralBinom (j + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (j + 1)
    have hD2 : ((j + 1 + 1 : ℕ) : ℚ) * ((2 * (j + 1 + 1) - 1).choose (j + 1 + 1 - 1) : ℚ) =
        (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
      have h := den_succ (j + 1)
      rw [show 2 * (j + 1 + 1) - 1 = 2 * (j + 1) + 1 by omega, show j + 1 + 1 - 1 = j + 1 by omega]
      exact_mod_cast h
    have hD1 : 2 * (((j + 1 : ℕ) : ℚ) * ((2 * (j + 1) - 1).choose (j + 1 - 1) : ℚ)) =
        ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ) := by
      have h1 := den_succ j
      have h2 := Nat.succ_mul_centralBinom_succ j
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show j + 1 - 1 = j by omega]
      have h3 : 2 * ((j + 1) * (2 * j + 1).choose j) = (j + 1) * Nat.centralBinom (j + 1) := by
        rw [h1, h2]
        ring
      exact_mod_cast h3
    have hne2 : (2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ) ≠ 0 :=
      mul_ne_zero (by positivity) hcb
    have hne1 : ((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ) ≠ 0 :=
      mul_ne_zero (by positivity) hcb
    have h2 : a (j + 1 + 1) * ((2 * ((j : ℚ) + 1) + 1) * (Nat.centralBinom (j + 1) : ℚ)) =
        ((∑ k ∈ Finset.range (j + 1 + 1), ((4290 * k + 367) * 3136 ^ (j + 1 + 1 - 1 - k) *
          ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ) : ℤ) : ℚ) := by
      rw [ha (j + 1 + 1), hD2, div_mul_cancel₀ _ hne2]
    have h1 : a (j + 1) * (((j : ℚ) + 1) * (Nat.centralBinom (j + 1) : ℚ)) =
        2 * ((∑ k ∈ Finset.range (j + 1), ((4290 * k + 367) * 3136 ^ (j + 1 - 1 - k) *
          ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ) : ℤ) : ℚ) := by
      have hD1ne : ((j + 1 : ℕ) : ℚ) * ((2 * (j + 1) - 1).choose (j + 1 - 1) : ℚ) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hD1
        exact hne1 hD1.symm
      rw [ha (j + 1), ← hD1, show ∀ s d : ℚ, s / d * (2 * d) = 2 * (s / d * d) from fun s d => by ring,
        div_mul_cancel₀ _ hD1ne]
    have hSq := congrArg (fun z : ℤ => (z : ℚ)) (hS (j + 1))
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hSq
    have hcbdef : ((2 * (j + 1)).choose (j + 1) : ℚ) = (Nat.centralBinom (j + 1) : ℚ) := rfl
    rw [hcbdef] at hSq
    apply mul_left_cancel₀ hcb
    push_cast
    push_cast at h1 h2 hSq
    linear_combination h2 - 1568 * h1 + hSq

lemma four_mul_a_aux (G H : MvPowerSeries (Fin 2) ℤ)
    (hL : Lop Da Db (X 0) (X 1) G H =
      2936 * (X 0 * X 1) * (1 - 784 * X 0 ^ 2 * X 1) - 17160 * (X 0 * X 1)) :
    ∀ n : ℕ, (4 : ℚ) * a (n + 1) = ((coeff (idx (2 * n + 1) (n + 1)) (E4of G H * xi) : ℤ) : ℚ) := by
  intro n
  induction n with
  | zero =>
    have h0 := a_rec 0
    rw [T_zero, T_zero] at h0
    have h1 := rec4_zero G H hL
    rw [show 2 * 0 + 1 = 1 by rfl, h1]
    push_cast at h0 ⊢
    linarith
  | succ j ih =>
    have h0 := a_rec (j + 1)
    have h1 := rec4_succ G H hL j
    have h1q := congrArg (fun z : ℤ => (z : ℚ)) h1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h1q
    rw [← ih] at h1q
    have hpos : (2 * ((j : ℚ) + 1) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    push_cast at h0 h1q ⊢
    linear_combination 4 * h0 - h1q

/-- Four times a(n) is an integer. -/
theorem four_mul_a (n : ℕ) : ∃ z : ℤ, (4 : ℚ) * a (n + 1) = z := by
  obtain ⟨W16, h16⟩ := exists_inv_of_const (1 - 16 * X 0 * X 1) (by simp)
  obtain ⟨W3, h3⟩ := exists_inv_of_const
    (1 - 16 * X 0 * X 1 + 240 * X 0 ^ 2 * X 1 + 256 * X 0 ^ 3 * X 1 ^ 2) (by simp)
  obtain ⟨W5, h5⟩ := exists_inv_of_const
    (1 + 12 * X 1 - 236 * X 0 * X 1 - 192 * X 0 * X 1 ^ 2 + 5824 * X 0 ^ 2 * X 1 ^ 2) (by simp)
  obtain ⟨WG, hG⟩ := exists_inv_of_const
    (1 - 25 * X 0 - 16 * X 0 * X 1 + 336 * X 0 ^ 2 * X 1) (by simp)
  have hL := cert Da Db (X 0) (X 1) W16 W3 W5 WG Da_u Da_v Db_u Db_v h16 h3 h5 hG
  exact ⟨_, four_mul_a_aux _ _ hL n⟩

theorem odd_den (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ (a n).den := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz⟩ := four_mul_a j
  have ha : a (j + 1) = (z : ℚ) / ((4 : ℤ) : ℚ) := by
    push_cast
    linarith
  intro hdvd
  have h1 : ((a (j + 1)).den : ℤ) ∣ 4 := by
    have h := Rat.den_dvd z 4
    rwa [Rat.divInt_eq_div, ← ha] at h
  have h2 : (p : ℤ) ∣ 4 := dvd_trans (by exact_mod_cast hdvd) h1
  have h3 : p ∣ 2 ^ 2 := by exact_mod_cast h2
  have h4 : p ∣ 2 := hp.dvd_of_dvd_pow h3
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)

end

end OMA.A336981

theorem OMA.solution : type_of% @OMA.S_oeis_a336981.main :=
  OMA.A336981.main_of (fun n p hn hp hp2 => OMA.A336981.odd_den n p hn hp hp2)
