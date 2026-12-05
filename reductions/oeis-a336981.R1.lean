import OMAStatements.S_oeis_a336981
import Mathlib

-- Reduction oeis-a336981.R1 of A336981 (Z.-W. Sun, Conjecture IX1(i)).
-- Credit: @MK-Henry
-- Write a(n) = S(n) / D(n) with S(n) = sum_(k<n) (4290k+367) 3136^(n-1-k) C(2k,k) T_k(14,1) T_k(17,16)
-- and D(n) = n C(2n-1,n-1). The two primes dividing 3136 = 2^6 7^2 are settled here, term by term.
--
-- p = 2 (s = binary digit sum): v2(D(n)) = s(n-1); T_k(14,1) = sum_i C(k,i) 12^(k-i) C(2i,i), from
--   x^2 + 14x + 1 = (x+1)^2 + 12x, hence 2^s(k) | T_k(14,1); 2^s(k) | C(2k,k) and 2^6 | 3136, so every
--   summand is divisible by 2^(6(n-1-k) + 2 s(k)) >= 2^(s(n-1)+1) for n >= 2. Hence 2 never divides
--   the denominator of a(n), and as soon as a(n) is an integer it is even for n >= 2.
--
-- p = 7: for (b,c) = (14,1) and (17,16) put f = x^2 + bx + c and T_k = [x^k] f^k. Both c and
--   d = b^2 - 4c are 7-adic units and 7 | T_3 (the digit 3 = (7-1)/2 is supersingular).
--   Step lemma (step): with f^7 = f(x^7) + 7h (Frobenius),
--     f^(7K+r) = sum_l C(K,l) 7^l h^l f^r f(x^7)^(K-l),
--   and the coefficient of x^(7K+r) in the l-th term only sees coefficients of f^(K-l) at distance
--   <= l from the centre. Those are integer combinations of T_(K-l), ..., T_K (span_up, span_low),
--   and the recurrence (n+1) d T_n = (2n+3) b T_(n+1) - (n+2) T_(n+2) (T_rec3) gives
--   7^mu | K(K-1)...(K-l+1) T_(K-l) once 7^mu | T_K, T_(K-1) (step_chain); the factor C(K,l) pays this
--   back up to v7(l!) <= l-1. Result: v7(T_(7K+r)) >= min(v7(T_r T_K), 1 + min(v7 T_K, v7 T_(K-1))).
--   Hence (pair_div): 7^E | 2K+1 implies 7^ceil(E/2) | T_K and 7^floor(E/2) | T_(K-1), and
--   (anchor_chain) 7^floor(E/2) | (2a-1)!! T_(K-a) for all a.
--   Final count (seven_term): D(n) divides C(2k,k) 2^m prod_(j=k..n-1) (2j+1), m = n-1-k; among the
--   m+1 odd numbers pick the one with the largest 7-adic valuation E, the others contribute at most
--   v7(a!) + v7(b!), a + b = m. Together with 7^2 | 3136 every summand of S(n) is divisible by
--   7^v7(D(n)), so 7 never divides the denominator of a(n).
--
-- What remains is integrality at the odd primes other than 7, where the summands do not suffice and
-- real cancellation is needed. Split by the CM field Q(sqrt(-15)) of the underlying Ramanujan-type
-- series sum_k t(k) = 5390/pi:
--   H1: odd primes p other than 7 with (-15/p) = -1,
--   H2: the other odd primes, (-15/p) = 1, and p = 3, 5.
-- Checked exactly: a(n) is an integer for n <= 12000 and even for 1 < n <= 12000. For p/2 < n <= p the
-- odd-prime part is the single congruence sum_(k <= (p-1)/2) (4290k+367) u_k 3136^(-k) = 0 mod p
-- (u_k = C(2k,k) T_k(14,1) T_k(17,16)), true for p < 140; see the notes on the problem page.

namespace OMA.R_oeis_a336981_R1

open OMA.S_oeis_a336981 Polynomial

def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → p ≠ 7 → jacobiSym (-15) p = -1 → ¬ p ∣ (a n).den

def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → jacobiSym (-15) p ≠ -1 → ¬ p ∣ (a n).den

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

/-- Coefficients above the centre are combinations of T_n, ..., T_(n+j). -/
lemma span_up (b c q M : ℤ) (hc : ∀ z : ℤ, q ∣ c * z → q ∣ z) (h2 : ∀ z : ℤ, q ∣ 2 * z → q ∣ z) :
    ∀ j n : ℕ, (∀ i, i ≤ j → q ∣ M * T (n + i) b c) →
      q ∣ M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + j) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro n h
    exact h 0 le_rfl
  | one =>
    intro n h
    have e := T_half_up b c n
    have h1 : q ∣ M * T (n + 1) b c - b * (M * T (n + 0) b c) :=
      dvd_sub (h 1 le_rfl) (Dvd.dvd.mul_left (h 0 (by omega)) b)
    apply hc
    apply h2
    have e2 : 2 * (c * (M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + 1))) =
        M * T (n + 1) b c - b * (M * T (n + 0) b c) := by
      rw [Nat.add_zero]
      linear_combination M * e
    rw [e2]
    exact h1
  | more j ih0 ih1 =>
    intro n h
    have hU := coeff_up b c n (n + j)
    have a1 := ih1 (n + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show n + (i + 1) = n + 1 + i by omega] at this)
    have a2 := ih0 n (fun i hi => h i (by omega))
    have a3 := ih1 n (fun i hi => h i (by omega))
    rw [show n + 1 + (j + 1) = n + j + 2 by omega] at a1
    rw [show n + (j + 1) = n + j + 1 by omega] at a3
    rw [show n + (j + 2) = n + j + 2 by omega]
    apply hc
    have e2 : c * (M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + j + 2)) =
        M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + j + 2) -
          M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + j) -
          b * (M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + j + 1)) := by
      linear_combination (-M) * hU
    rw [e2]
    exact dvd_sub (dvd_sub a1 a2) (Dvd.dvd.mul_left a3 b)

/-- Coefficients below the centre are combinations of T_n, ..., T_(n+j) as well. -/
lemma span_low (b c q M : ℤ) (h2 : ∀ z : ℤ, q ∣ 2 * z → q ∣ z) :
    ∀ j m : ℕ, (∀ i, i ≤ j → q ∣ M * T (m + j + i) b c) →
      q ∣ M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (m + j)).coeff m := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro m h
    exact h 0 le_rfl
  | one =>
    intro m h
    have e := T_half_low b c m
    have h1 : q ∣ M * T (m + 1 + 1) b c - b * (M * T (m + 1 + 0) b c) :=
      dvd_sub (h 1 le_rfl) (Dvd.dvd.mul_left (h 0 (by omega)) b)
    apply h2
    have e2 : 2 * (M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (m + 1)).coeff m) =
        M * T (m + 1 + 1) b c - b * (M * T (m + 1 + 0) b c) := by
      rw [Nat.add_zero]
      linear_combination M * e
    rw [e2]
    exact h1
  | more j ih0 ih1 =>
    intro m h
    have hU := coeff_up b c (m + j + 2) m
    have a1 := ih1 (m + 2) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show m + (j + 2) + (i + 1) = m + 2 + (j + 1) + i by omega] at this)
    have a2 := ih1 (m + 1) (fun i hi => by
      have := h i (by omega)
      rwa [show m + (j + 2) + i = m + 1 + (j + 1) + i by omega] at this)
    have a3 := ih0 (m + 2) (fun i hi => by
      have := h i (by omega)
      rwa [show m + (j + 2) + i = m + 2 + j + i by omega] at this)
    rw [show m + 2 + (j + 1) = m + j + 2 + 1 by omega] at a1
    rw [show m + 1 + (j + 1) = m + j + 2 by omega] at a2
    rw [show m + 2 + j = m + j + 2 by omega] at a3
    rw [show m + (j + 2) = m + j + 2 by omega]
    have e2 : M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (m + j + 2)).coeff m =
        M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (m + j + 2 + 1)).coeff (m + 2) -
          b * (M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (m + j + 2)).coeff (m + 1)) -
          c * (M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (m + j + 2)).coeff (m + 2)) := by
      linear_combination (-M) * hU
    rw [e2]
    exact dvd_sub (dvd_sub a1 (Dvd.dvd.mul_left a2 b)) (Dvd.dvd.mul_left a3 c)

lemma prime_seven_int : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- Frobenius: f^7 = f(X^7) + 7 h. -/
lemma frob_seven (f : ℤ[X]) (hf : f.natDegree ≤ 2) :
    ∃ h : ℤ[X], f ^ 7 = expand ℤ 7 f + C 7 * h ∧ h.natDegree ≤ 14 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have key : (f ^ 7 - expand ℤ 7 f).map (Int.castRingHom (ZMod 7)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self]
  have hdvd : C (7 : ℤ) ∣ f ^ 7 - expand ℤ 7 f := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h1 := congrArg (fun p => p.coeff i) key
    simp only [coeff_map, coeff_zero, eq_intCast] at h1
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 h1
  obtain ⟨h, hh⟩ := hdvd
  refine ⟨h, by rw [← hh]; ring, ?_⟩
  have h1 : (C (7 : ℤ) * h).natDegree = h.natDegree := natDegree_C_mul (by norm_num)
  rw [← h1, ← hh]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_pow_le.trans (by omega)
  · rw [natDegree_expand]
    omega

/-- The coefficient of X^(7K+r) in P * Q(X^7) only sees the coefficients Q_(K-i), r + 7i ≤ deg P. -/
lemma coeff_mul_expand_dvd (q M : ℤ) (P Q : ℤ[X]) (K r D : ℕ) (hr : r < 7)
    (hP : P.natDegree ≤ D)
    (H : ∀ i, r + 7 * i ≤ D → i ≤ K → q ∣ M * (P.coeff (r + 7 * i) * Q.coeff (K - i))) :
    q ∣ M * (P * expand ℤ 7 Q).coeff (7 * K + r) := by
  rw [coeff_mul, Finset.mul_sum]
  apply Finset.dvd_sum
  intro x hx
  have hx' : x.1 + x.2 = 7 * K + r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_expand (by norm_num : 0 < 7)]
  split_ifs with h7
  · obtain ⟨w, hw⟩ := h7
    have hwK : w ≤ K := by omega
    by_cases hD : x.1 ≤ D
    · have hi := H (K - w) (by omega) (by omega)
      rw [show r + 7 * (K - w) = x.1 by omega, show K - (K - w) = w by omega] at hi
      rw [hw, Nat.mul_div_cancel_left w (by norm_num : 0 < 7)]
      exact hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, mul_zero]
      exact dvd_zero _
  · rw [mul_zero, mul_zero]
    exact dvd_zero _

/-- Going down from T_K, T_(K-1): 7^μ divides K (K-1) ... (K-l+1) T_(K-l). -/
lemma step_chain (b c : ℤ) (hd : ¬ (7 : ℤ) ∣ b ^ 2 - 4 * c) (K μ : ℕ)
    (h1 : (7 : ℤ) ^ μ ∣ T K b c) (h0 : (7 : ℤ) ^ μ ∣ T (K - 1) b c) :
    ∀ l n : ℕ, K = n + l →
      (7 : ℤ) ^ μ ∣ (∏ t ∈ Finset.range l, ((K : ℤ) - (t : ℤ))) * T n b c := by
  intro l
  induction l using Nat.twoStepInduction with
  | zero =>
    intro n hn
    rw [Finset.prod_range_zero, one_mul]
    rw [hn, Nat.add_zero] at h1
    exact h1
  | one =>
    intro n hn
    rw [hn, Nat.add_sub_cancel] at h0
    exact Dvd.dvd.mul_left h0 _
  | more l ih0 ih1 =>
    intro n hn
    have e3 := T_rec3 b c n
    have a1 := ih1 (n + 1) (by omega)
    have a0 := ih0 (n + 2) (by omega)
    rw [Finset.prod_range_succ] at a1
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hK1 : (K : ℤ) - (l : ℤ) = (n : ℤ) + 2 := by
      rw [hn]
      push_cast
      ring
    have hK2 : (K : ℤ) - ((l + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      rw [hn]
      push_cast
      ring
    rw [hK1] at a1
    rw [hK1, hK2]
    apply prime_seven_int.pow_dvd_of_dvd_mul_left μ hd
    have e : (b ^ 2 - 4 * c) * ((∏ t ∈ Finset.range l, ((K : ℤ) - (t : ℤ))) * ((n : ℤ) + 2) *
        ((n : ℤ) + 1) * T n b c) =
        (2 * (n : ℤ) + 3) * b * ((∏ t ∈ Finset.range l, ((K : ℤ) - (t : ℤ))) * ((n : ℤ) + 2) *
          T (n + 1) b c) -
        ((n : ℤ) + 2) ^ 2 * ((∏ t ∈ Finset.range l, ((K : ℤ) - (t : ℤ))) * T (n + 2) b c) := by
      linear_combination ((∏ t ∈ Finset.range l, ((K : ℤ) - (t : ℤ))) * ((n : ℤ) + 2)) * e3
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left a1 _) (Dvd.dvd.mul_left a0 _)

/-- All coefficients of f^n at distance ≤ l from the centre inherit divisibility from T_n..T_(n+l). -/
lemma step_window (b c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (μ : ℕ) (M : ℤ) (n l : ℕ)
    (hT : ∀ i, i ≤ l → (7 : ℤ) ^ μ ∣ M * T (n + i) b c) (p : ℕ) (hp1 : n ≤ p + l)
    (hp2 : p ≤ n + l) :
    (7 : ℤ) ^ μ ∣ M * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff p := by
  have hcz : ∀ z : ℤ, (7 : ℤ) ^ μ ∣ c * z → (7 : ℤ) ^ μ ∣ z := fun z hz =>
    prime_seven_int.pow_dvd_of_dvd_mul_left μ hc hz
  have h2z : ∀ z : ℤ, (7 : ℤ) ^ μ ∣ 2 * z → (7 : ℤ) ^ μ ∣ z := fun z hz =>
    prime_seven_int.pow_dvd_of_dvd_mul_left μ (by norm_num) hz
  rcases le_total n p with hnp | hpn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnp
    exact span_up b c _ M hcz h2z j n (fun i hi => hT i (by omega))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpn
    exact span_low b c _ M h2z j p (fun i hi => hT i (by omega))

/-- If 7^s divides M x with M a positive integer, then 7^(s - v7(M)) divides x. -/
lemma pow_dvd_cancel (M : ℕ) (hM : M ≠ 0) (s : ℕ) (x : ℤ) (h : (7 : ℤ) ^ s ∣ (M : ℤ) * x) :
    (7 : ℤ) ^ (s - padicValNat 7 M) ∣ x := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨e, M', hM', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM 7 (by norm_num)
  have hM0 : M' ≠ 0 := by
    rintro rfl
    exact hM' (dvd_zero 7)
  have hv : padicValNat 7 (7 ^ e * M') = e := by
    rw [padicValNat.mul (by positivity) hM0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hM', add_zero]
  rw [hv]
  rcases le_or_gt s e with hse | hse
  · rw [Nat.sub_eq_zero_of_le hse, pow_zero]
    exact one_dvd _
  · have e1 : (7 : ℤ) ^ s = 7 ^ e * 7 ^ (s - e) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1] at h
    push_cast at h
    rw [mul_assoc] at h
    have h' := (mul_dvd_mul_iff_left (pow_ne_zero e (by norm_num : (7 : ℤ) ≠ 0))).mp h
    have hM'' : ¬ (7 : ℤ) ∣ (M' : ℤ) := by exact_mod_cast hM'
    exact prime_seven_int.pow_dvd_of_dvd_mul_left _ hM'' h'

lemma val_factorial_seven (l : ℕ) : 6 * padicValNat 7 l.factorial ≤ l := by
  have h6 := @sub_one_mul_padicValNat_factorial 7 ⟨by norm_num⟩ l
  have h6' : 6 * padicValNat 7 l.factorial = l - (Nat.digits 7 l).sum := h6
  omega

/-- The step lemma: T_(7K+r) from T_K and T_(K-1). -/
lemma step (b c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (hd : ¬ (7 : ℤ) ∣ b ^ 2 - 4 * c) (K r μ ν : ℕ)
    (hr : r < 7) (h1 : (7 : ℤ) ^ μ ∣ T K b c) (h0 : (7 : ℤ) ^ μ ∣ T (K - 1) b c)
    (hν : (7 : ℤ) ^ ν ∣ T r b c * T K b c) (hνμ : ν ≤ μ + 1) :
    (7 : ℤ) ^ ν ∣ T (7 * K + r) b c := by
  have hfd : (X ^ 2 + C b * X + C c : ℤ[X]).natDegree ≤ 2 := by compute_degree
  obtain ⟨h, hh, hdeg⟩ := frob_seven (X ^ 2 + C b * X + C c : ℤ[X]) hfd
  have hexp : (X ^ 2 + C b * X + C c : ℤ[X]) ^ (7 * K + r) =
      ∑ l ∈ Finset.range (K + 1), C ((7 : ℤ) ^ l * (K.choose l : ℤ)) *
        (((X ^ 2 + C b * X + C c : ℤ[X]) ^ r * h ^ l) *
          expand ℤ 7 ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (K - l))) := by
    rw [pow_add, pow_mul, hh, add_comm (expand ℤ 7 _) _, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    ring
  show (7 : ℤ) ^ ν ∣ ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (7 * K + r)).coeff (7 * K + r)
  rw [hexp, finsetSum_coeff]
  apply Finset.dvd_sum
  intro l hl
  have hlK : l ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [coeff_C_mul]
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · have h9 := coeff_mul_expand_dvd ((7 : ℤ) ^ ν) 1 ((X ^ 2 + C b * X + C c : ℤ[X]) ^ r)
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ K) K r (2 * r) hr
      (natDegree_pow_le.trans (by nlinarith)) (fun i hi hiK => by
        obtain rfl : i = 0 := by omega
        rw [one_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
        exact hν)
    rw [one_mul] at h9
    rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, pow_zero, mul_one,
      Nat.sub_zero]
    exact h9
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + l := ⟨K - l, by omega⟩
    have hch := step_chain b c hd (n + l) μ h1 h0
    have hT : ∀ i, i ≤ l → (7 : ℤ) ^ μ ∣
        (∏ t ∈ Finset.range l, (((n + l : ℕ) : ℤ) - (t : ℤ))) * T (n + i) b c := by
      intro i hi
      have h5 := hch (l - i) (n + i) (by omega)
      have hsub : (∏ t ∈ Finset.range (l - i), (((n + l : ℕ) : ℤ) - (t : ℤ))) ∣
          (∏ t ∈ Finset.range l, (((n + l : ℕ) : ℤ) - (t : ℤ))) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (by omega))
      obtain ⟨u, hu⟩ := hsub
      rw [hu, mul_right_comm]
      exact Dvd.dvd.mul_right h5 u
    have hX : (7 : ℤ) ^ μ ∣ (∏ t ∈ Finset.range l, (((n + l : ℕ) : ℤ) - (t : ℤ))) *
        (((X ^ 2 + C b * X + C c : ℤ[X]) ^ r * h ^ l) *
          expand ℤ 7 ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + l - l))).coeff (7 * (n + l) + r) := by
      apply coeff_mul_expand_dvd _ _ _ _ (n + l) r (2 * r + 14 * l) hr
      · refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by nlinarith))
          (natDegree_pow_le.trans (by nlinarith)))
      · intro i hi hiK
        rw [Nat.add_sub_cancel]
        have h6 := step_window b c hc μ _ n l hT (n + l - i) (by omega) (by omega)
        rw [mul_left_comm]
        exact Dvd.dvd.mul_left h6 _
    -- the product is l! * C(n+l, l)
    have hPk : (∏ t ∈ Finset.range l, (((n + l : ℕ) : ℤ) - (t : ℤ))) =
        (l.factorial : ℤ) * ((n + l).choose l : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro t ht
      rw [Nat.cast_sub (by have := Finset.mem_range.mp ht; omega)]
    rw [hPk, mul_assoc] at hX
    have h7 := pow_dvd_cancel l.factorial (Nat.factorial_ne_zero l) μ _ hX
    have hval := val_factorial_seven l
    have hle : ν ≤ l + (μ - padicValNat 7 l.factorial) := by omega
    refine dvd_trans (pow_dvd_pow 7 hle) ?_
    rw [pow_add, mul_assoc]
    exact mul_dvd_mul_left _ h7

/-- If 7 divides T_3 (digit 3 is supersingular): 7^E | 2K+1 forces 7^ceil(E/2) | T_K and
7^floor(E/2) | T_(K-1). -/
lemma pair_div (b c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (hd : ¬ (7 : ℤ) ∣ b ^ 2 - 4 * c)
    (h3 : (7 : ℤ) ∣ T 3 b c) :
    ∀ E K : ℕ, 7 ^ E ∣ 2 * K + 1 →
      (7 : ℤ) ^ ((E + 1) / 2) ∣ T K b c ∧ (7 : ℤ) ^ (E / 2) ∣ T (K - 1) b c := by
  intro E
  induction E with
  | zero =>
    intro K _
    simp
  | succ E ih =>
    intro K hK
    have h7 : 7 ∣ 2 * K + 1 := dvd_trans (dvd_pow_self 7 (Nat.succ_ne_zero E)) hK
    obtain ⟨K', rfl⟩ : ∃ K', K = 7 * K' + 3 := ⟨K / 7, by omega⟩
    have hK' : 7 ^ E ∣ 2 * K' + 1 := by
      have e : 2 * (7 * K' + 3) + 1 = 7 * (2 * K' + 1) := by ring
      rw [e, pow_succ'] at hK
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hK
    obtain ⟨i1, i0⟩ := ih K' hK'
    have j1 : (7 : ℤ) ^ (E / 2) ∣ T K' b c := dvd_trans (pow_dvd_pow 7 (by omega)) i1
    constructor
    · apply step b c hc hd K' 3 (E / 2) ((E + 1 + 1) / 2) (by norm_num) j1 i0 _ (by omega)
      have e : (E + 1 + 1) / 2 = 1 + E / 2 := by omega
      rw [e, pow_add, pow_one]
      exact mul_dvd_mul h3 j1
    · rw [show 7 * K' + 3 - 1 = 7 * K' + 2 by omega]
      apply step b c hc hd K' 2 (E / 2) ((E + 1) / 2) (by norm_num) j1 i0 _ (by omega)
      exact Dvd.dvd.mul_left i1 _

/-- Going down from an anchor K with 7^s | 2K+1: 7^s divides (2a-1)!! T_(K-a). -/
lemma anchor_chain (b c : ℤ) (hd : ¬ (7 : ℤ) ∣ b ^ 2 - 4 * c) (K s : ℕ)
    (hs : (7 : ℤ) ^ s ∣ 2 * (K : ℤ) + 1)
    (h1 : (7 : ℤ) ^ s ∣ T K b c) (h0 : (7 : ℤ) ^ s ∣ T (K - 1) b c) :
    ∀ a n : ℕ, K = n + a →
      (7 : ℤ) ^ s ∣ ((∏ t ∈ Finset.range a, (2 * t + 1) : ℕ) : ℤ) * T n b c := by
  intro a
  induction a using Nat.twoStepInduction with
  | zero =>
    intro n hn
    rw [Finset.prod_range_zero, Nat.cast_one, one_mul]
    rw [hn, Nat.add_zero] at h1
    exact h1
  | one =>
    intro n hn
    rw [hn, Nat.add_sub_cancel] at h0
    exact Dvd.dvd.mul_left h0 _
  | more a ih0 ih1 =>
    intro n hn
    have e3 := T_rec3 b c n
    have a1 := ih1 (n + 1) (by omega)
    have a0 := ih0 (n + 2) (by omega)
    rw [Finset.prod_range_succ] at a1
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    apply prime_seven_int.pow_dvd_of_dvd_mul_left s hd
    have hKc : (K : ℤ) = (n : ℤ) + (a : ℤ) + 2 := by
      rw [hn]
      push_cast
      ring
    have e : (b ^ 2 - 4 * c) * ((((∏ t ∈ Finset.range a, (2 * t + 1)) * (2 * a + 1) *
        (2 * (a + 1) + 1) : ℕ) : ℤ) * T n b c) =
        (2 * (K : ℤ) + 1) * ((((∏ t ∈ Finset.range a, (2 * t + 1) : ℕ) : ℤ) * (2 * (a : ℤ) + 1)) *
          (b ^ 2 - 4 * c) * T n b c) -
        2 * (2 * (n : ℤ) + 3) * b * ((((∏ t ∈ Finset.range a, (2 * t + 1)) * (2 * a + 1) : ℕ) : ℤ) *
          T (n + 1) b c) +
        2 * ((n : ℤ) + 2) * (2 * (a : ℤ) + 1) * (((∏ t ∈ Finset.range a, (2 * t + 1) : ℕ) : ℤ) *
          T (n + 2) b c) := by
      rw [hKc]
      push_cast
      linear_combination (-2 * ((∏ t ∈ Finset.range a, (2 * (t : ℤ) + 1))) * (2 * (a : ℤ) + 1)) * e3
    rw [e]
    exact dvd_add (dvd_sub (Dvd.dvd.mul_right hs _) (Dvd.dvd.mul_left a1 _))
      (Dvd.dvd.mul_left a0 _)

lemma T3_14 : (7 : ℤ) ∣ T 3 14 1 := by
  have r0 := T_rec3 14 1 0
  have r1 := T_rec3 14 1 1
  rw [T_zero, T_one] at r0
  rw [T_one] at r1
  norm_num at r0 r1
  omega

lemma T3_17 : (7 : ℤ) ∣ T 3 17 16 := by
  have r0 := T_rec3 17 16 0
  have r1 := T_rec3 17 16 1
  rw [T_zero, T_one] at r0
  rw [T_one] at r1
  norm_num at r0 r1
  omega

/-- Two odd numbers 2x+1, 2y+1 at distance 2d: the smaller 7-adic valuation is at most v7(d). -/
lemma val_le_of_two (x y d : ℕ) (hd : 0 < d)
    (hxy : 2 * x + 1 + 2 * d = 2 * y + 1 ∨ 2 * y + 1 + 2 * d = 2 * x + 1)
    (hle : padicValNat 7 (2 * x + 1) ≤ padicValNat 7 (2 * y + 1)) :
    padicValNat 7 (2 * x + 1) ≤ padicValNat 7 d := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨s, hs⟩ : ∃ s, s = padicValNat 7 (2 * x + 1) := ⟨_, rfl⟩
  rw [← hs] at hle ⊢
  have hx : 7 ^ s ∣ 2 * x + 1 := by
    rw [hs]
    exact pow_padicValNat_dvd
  have hy : 7 ^ s ∣ 2 * y + 1 := dvd_trans (pow_dvd_pow 7 hle) pow_padicValNat_dvd
  have h2d : 7 ^ s ∣ 2 * d := by
    rcases hxy with h | h
    · exact (Nat.dvd_add_right hx).mp (by rw [h]; exact hy)
    · exact (Nat.dvd_add_right hy).mp (by rw [h]; exact hx)
  have hcop : Nat.Coprime (7 ^ s) 2 := Nat.Coprime.pow_left _ (by norm_num)
  have hdd : 7 ^ s ∣ d := hcop.dvd_of_dvd_mul_left h2d
  exact (padicValNat_dvd_iff_le hd.ne').mp hdd

lemma sum_val_factorial (a : ℕ) :
    ∑ t ∈ Finset.range a, padicValNat 7 (t + 1) = padicValNat 7 a.factorial := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero a), add_comm]

/-- Among m+1 consecutive odd numbers, all 7-adic valuations but the largest add up to at most
v7(a!) + v7(b!), a + b = m. -/
lemma sum_val_le (k m : ℕ) : ∃ a b : ℕ, a + b = m ∧
    ∑ i ∈ Finset.range (m + 1), padicValNat 7 (2 * (k + i) + 1) ≤
      padicValNat 7 (2 * (k + a) + 1) + padicValNat 7 a.factorial + padicValNat 7 b.factorial := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1))
    (fun i => padicValNat 7 (2 * (k + i) + 1)) ⟨0, by simp⟩
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  refine ⟨a, m - a, by omega, ?_⟩
  have hm : m + 1 = a + (m - a + 1) := by omega
  rw [hm, Finset.sum_range_add, Finset.sum_range_succ']
  have hL : ∑ i ∈ Finset.range a, padicValNat 7 (2 * (k + i) + 1) ≤
      padicValNat 7 a.factorial := by
    rw [← sum_val_factorial, ← Finset.sum_range_reflect (fun j => padicValNat 7 (j + 1)) a]
    apply Finset.sum_le_sum
    intro i hi
    have hia := Finset.mem_range.mp hi
    have h5 := val_le_of_two (k + i) (k + a) (a - i) (by omega) (Or.inl (by omega))
      (hmax i (Finset.mem_range.mpr (by omega)))
    rw [show a - 1 - i + 1 = a - i by omega]
    exact h5
  have hR : ∑ t ∈ Finset.range (m - a), padicValNat 7 (2 * (k + (a + (t + 1))) + 1) ≤
      padicValNat 7 (m - a).factorial := by
    rw [← sum_val_factorial]
    apply Finset.sum_le_sum
    intro t ht
    have hta := Finset.mem_range.mp ht
    exact val_le_of_two (k + (a + (t + 1))) (k + a) (t + 1) (by omega) (Or.inr (by omega))
      (hmax _ (Finset.mem_range.mpr (by omega)))
  have e0 : padicValNat 7 (2 * (k + (a + 0)) + 1) = padicValNat 7 (2 * (k + a) + 1) := rfl
  omega

lemma val_prod_odd (k N : ℕ) :
    padicValNat 7 (∏ i ∈ Finset.range N, (2 * (k + i) + 1)) =
      ∑ i ∈ Finset.range N, padicValNat 7 (2 * (k + i) + 1) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ,
      padicValNat.mul (Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)) (by omega), ih]

lemma cb_prod (k m : ℕ) :
    Nat.centralBinom (k + m) * ∏ i ∈ Finset.range m, (k + 1 + i) =
      Nat.centralBinom k * 2 ^ m * ∏ i ∈ Finset.range m, (2 * (k + i) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← Nat.add_assoc]
    have h := Nat.succ_mul_centralBinom_succ (k + m)
    have e1 : Nat.centralBinom (k + m + 1) * ((∏ i ∈ Finset.range m, (k + 1 + i)) * (k + 1 + m)) =
        ((k + m + 1) * Nat.centralBinom (k + m + 1)) * ∏ i ∈ Finset.range m, (k + 1 + i) := by
      ring
    have e2 : 2 * (2 * (k + m) + 1) * Nat.centralBinom (k + m) *
        ∏ i ∈ Finset.range m, (k + 1 + i) =
        2 * (2 * (k + m) + 1) * (Nat.centralBinom (k + m) * ∏ i ∈ Finset.range m, (k + 1 + i)) := by
      ring
    rw [e1, h, e2, ih]
    ring

lemma oddprod_dvd (a : ℕ) : (∏ t ∈ Finset.range a, (2 * t + 1)) ∣ (2 * a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]
    refine Dvd.dvd.mul_left ?_ _
    rw [mul_comm]
    exact mul_dvd_mul_left _ ih

lemma val_oddprod (a : ℕ) : 6 * padicValNat 7 (∏ t ∈ Finset.range a, (2 * t + 1)) ≤ 2 * a := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 : padicValNat 7 (∏ t ∈ Finset.range a, (2 * t + 1)) ≤ padicValNat 7 (2 * a).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      (dvd_trans pow_padicValNat_dvd (oddprod_dvd a))
  have h2 := val_factorial_seven (2 * a)
  omega

/-- 7^ceil(E/2) divides T_k, E = v7(2k+1). -/
lemma T_anchor0 (b c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (hd : ¬ (7 : ℤ) ∣ b ^ 2 - 4 * c)
    (h3 : (7 : ℤ) ∣ T 3 b c) (k : ℕ) :
    (7 : ℤ) ^ ((padicValNat 7 (2 * k + 1) + 1) / 2) ∣ T k b c :=
  (pair_div b c hc hd h3 _ k pow_padicValNat_dvd).1

/-- 7^(floor(E/2) - v7((2a-1)!!)) divides T_k, E = v7(2(k+a)+1). -/
lemma T_anchor (b c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (hd : ¬ (7 : ℤ) ∣ b ^ 2 - 4 * c)
    (h3 : (7 : ℤ) ∣ T 3 b c) (k a : ℕ) :
    (7 : ℤ) ^ (padicValNat 7 (2 * (k + a) + 1) / 2 -
      padicValNat 7 (∏ t ∈ Finset.range a, (2 * t + 1))) ∣ T k b c := by
  have hK : 7 ^ padicValNat 7 (2 * (k + a) + 1) ∣ 2 * (k + a) + 1 := pow_padicValNat_dvd
  obtain ⟨p1, p0⟩ := pair_div b c hc hd h3 _ (k + a) hK
  have hKz : ((7 ^ padicValNat 7 (2 * (k + a) + 1) : ℕ) : ℤ) ∣ ((2 * (k + a) + 1 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hK
  push_cast at hKz
  have hs : (7 : ℤ) ^ (padicValNat 7 (2 * (k + a) + 1) / 2) ∣ 2 * ((k + a : ℕ) : ℤ) + 1 := by
    push_cast
    exact dvd_trans (pow_dvd_pow 7 (Nat.div_le_self _ 2)) hKz
  have q1 : (7 : ℤ) ^ (padicValNat 7 (2 * (k + a) + 1) / 2) ∣ T (k + a) b c :=
    dvd_trans (pow_dvd_pow 7 (by omega)) p1
  have h5 := anchor_chain b c hd (k + a) _ hs q1 p0 a k rfl
  exact pow_dvd_cancel _ (Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)) _ _ h5

/-- Every summand of S(n) is divisible by the full power of 7 in n C(2n-1, n-1). -/
theorem seven_term (n k : ℕ) (hk : k < n) :
    (7 : ℤ) ^ padicValNat 7 (n * (2 * n - 1).choose (n - 1)) ∣
      ((4290 * k + 367) * 3136 ^ (n - 1 - k) * ((2 * k).choose k : ℤ) * T k 14 1 *
        T k 17 16 : ℤ) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m + 1 := ⟨n - k - 1, by omega⟩
  rw [show k + m + 1 - 1 - k = m by omega, show 2 * (k + m + 1) - 1 = 2 * (k + m) + 1 by omega,
    show k + m + 1 - 1 = k + m by omega]
  have hD : (k + m + 1) * (2 * (k + m) + 1).choose (k + m) =
      (2 * (k + m) + 1) * Nat.centralBinom (k + m) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.add_one_mul_choose_eq, Nat.choose_symm_half]
    exact Nat.mul_comm _ _
  have hdiv : (2 * (k + m) + 1) * Nat.centralBinom (k + m) * ∏ i ∈ Finset.range m, (k + 1 + i) =
      Nat.centralBinom k * 2 ^ m * ∏ i ∈ Finset.range (m + 1), (2 * (k + i) + 1) := by
    rw [Finset.prod_range_succ, mul_assoc, cb_prod]
    ring
  rw [hD]
  obtain ⟨V, hVdef⟩ : ∃ V, V = padicValNat 7 ((2 * (k + m) + 1) * Nat.centralBinom (k + m)) :=
    ⟨_, rfl⟩
  rw [← hVdef]
  have hV : V ≤ padicValNat 7 (Nat.centralBinom k) +
      ∑ i ∈ Finset.range (m + 1), padicValNat 7 (2 * (k + i) + 1) := by
    have h7 : 7 ^ V ∣ Nat.centralBinom k * 2 ^ m *
        ∏ i ∈ Finset.range (m + 1), (2 * (k + i) + 1) := by
      rw [hVdef]
      exact dvd_trans pow_padicValNat_dvd (Dvd.intro _ hdiv)
    have hpp : (∏ i ∈ Finset.range (m + 1), (2 * (k + i) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
    have hcb := Nat.centralBinom_ne_zero k
    have h2m : (2 : ℕ) ^ m ≠ 0 := by positivity
    rw [padicValNat_dvd_iff_le (mul_ne_zero (mul_ne_zero hcb h2m) hpp),
      padicValNat.mul (mul_ne_zero hcb h2m) hpp, padicValNat.mul hcb h2m, val_prod_odd] at h7
    have h20 : padicValNat 7 (2 ^ m) = 0 := padicValNat.eq_zero_of_not_dvd (fun h => by
      have h8 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h
      omega)
    omega
  obtain ⟨a, b', hab, hsum⟩ := sum_val_le k m
  obtain ⟨t, ht14, ht17, htV⟩ : ∃ t : ℕ, (7 : ℤ) ^ t ∣ T k 14 1 ∧ (7 : ℤ) ^ t ∣ T k 17 16 ∧
      V ≤ padicValNat 7 (Nat.centralBinom k) + 2 * m + 2 * t := by
    by_cases ha : a = 0
    · subst ha
      have e0 : padicValNat 7 (2 * (k + 0) + 1) = padicValNat 7 (2 * k + 1) := rfl
      have f0 : padicValNat 7 (Nat.factorial 0) = 0 := by simp
      refine ⟨(padicValNat 7 (2 * k + 1) + 1) / 2,
        T_anchor0 14 1 (by norm_num) (by norm_num) T3_14 k,
        T_anchor0 17 16 (by norm_num) (by norm_num) T3_17 k, ?_⟩
      have hb := val_factorial_seven b'
      omega
    · refine ⟨padicValNat 7 (2 * (k + a) + 1) / 2 -
          padicValNat 7 (∏ t ∈ Finset.range a, (2 * t + 1)),
        T_anchor 14 1 (by norm_num) (by norm_num) T3_14 k a,
        T_anchor 17 16 (by norm_num) (by norm_num) T3_17 k a, ?_⟩
      have hw := val_oddprod a
      have ha' := val_factorial_seven a
      have hb := val_factorial_seven b'
      omega
  have hc0 : (7 : ℤ) ^ padicValNat 7 (Nat.centralBinom k) ∣ ((2 * k).choose k : ℤ) := by
    have h : 7 ^ padicValNat 7 (Nat.centralBinom k) ∣ Nat.centralBinom k := pow_padicValNat_dvd
    have h' : 7 ^ padicValNat 7 (Nat.centralBinom k) ∣ (2 * k).choose k := h
    exact_mod_cast h'
  have h49 : (7 : ℤ) ^ (2 * m) ∣ 3136 ^ m := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by norm_num) m
  have hall : (7 : ℤ) ^ (padicValNat 7 (Nat.centralBinom k) + 2 * m + 2 * t) ∣
      ((2 * k).choose k : ℤ) * 3136 ^ m * (T k 14 1 * T k 17 16) := by
    rw [pow_add, pow_add, two_mul t, pow_add]
    exact mul_dvd_mul (mul_dvd_mul hc0 h49) (mul_dvd_mul ht14 ht17)
  refine dvd_trans (pow_dvd_pow 7 htV) (dvd_trans hall ?_)
  exact Dvd.intro (4290 * (k : ℤ) + 367) (by ring)

/-- 7 never divides the denominator of a(n). -/
theorem seven_den (n : ℕ) (hn : 1 ≤ n) : ¬ 7 ∣ (a n).den := by
  have ha : a n = ((∑ k ∈ Finset.range n, ((4290 * k + 367) * 3136 ^ (n - 1 - k) *
      ((2 * k).choose k : ℤ) * T k 14 1 * T k 17 16 : ℤ) : ℤ) : ℚ) /
        ((n * (2 * n - 1).choose (n - 1) : ℕ) : ℚ) := by
    simp only [a, Nat.cast_mul]
  rw [ha]
  apply den_not_dvd (by norm_num) (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
  apply Finset.dvd_sum
  intro k hk
  exact_mod_cast seven_term n k (Finset.mem_range.mp hk)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336981.main := by
  intro h1 h2
  apply main_of
  intro n p hn hp hp2
  by_cases h7 : p = 7
  · subst h7
    exact seven_den n hn
  · by_cases hj : jacobiSym (-15) p = -1
    · exact h1 n p hn hp hp2 h7 hj
    · exact h2 n p hn hp hp2 hj

end OMA.R_oeis_a336981_R1
