import OMAStatements.S_oeis_a336982
import Mathlib

/-! The valuation of Sun's sequence at two is exactly twice the binary digit
sum of n-1 minus two. The two remaining tasks concern odd prime divisors
of the defining denominator. Seven is the unique odd divisor of 3136. -/

namespace OMA.R_oeis_a336982_R1
open OMA.S_oeis_a336982 Polynomial

/-- The seven-adic part of the defining denominator divides the numerator. -/
def H1 : Prop := ∀ m : ℕ, 0 < m →
  let D : ℤ := 2*((m:ℤ)+1)*(m+1).centralBinom
  let N : ℤ := ∑ k ∈ Finset.range (m+1), 3136^(m-k)*((540*(k:ℤ)+137) * k.centralBinom * T k 2 81 * T k 14 81)
  padicValInt 7 D ≤ padicValInt 7 N

/-- Odd denominator primes coprime to 3136 also divide the numerator
to at least the same order. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∀ p : ℕ, p.Prime → 2 < p → p ≠ 7 →
  let D : ℤ := 2*((m:ℤ)+1)*(m+1).centralBinom
  let N : ℤ := ∑ k ∈ Finset.range (m+1), 3136^(m-k)*((540*(k:ℤ)+137) * k.centralBinom * T k 2 81 * T k 14 81)
  p ∣ D.natAbs → padicValInt p D ≤ padicValInt p N

theorem expansion (k : ℕ) (b : ℤ) :
    T k b 81 = ∑ j ∈ Finset.range (k+1),
      (k.choose j : ℤ) * (b-18)^j * 9^(k-j) * (Nat.centralBinom (k-j) : ℤ) := by
  have hp : (X ^ 2 + C b * X + C 81 : ℤ[X]) =
      C (b-18) * X + (X + C 9)^2 := by simp only [map_sub, C_ofNat]; ring
  rw [T, hp, add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  have he : (C (b-18) * X : ℤ[X])^j * ((X + C 9)^2)^(k-j) * (k.choose j : ℤ[X]) =
      (((X+C 9)^(2*(k-j)) * X^j) * C ((b-18)^j * (k.choose j : ℤ))) := by
    simp only [mul_pow, ← pow_mul, map_mul, map_pow, map_natCast]
    ring
  rw [he, coeff_mul_C, coeff_mul_X_pow', if_pos hjk, coeff_X_add_C_pow]
  rw [show 2*(k-j)-(k-j) = k-j by omega]
  unfold Nat.centralBinom
  ring

theorem factor_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization 2 = a.factorization 2 + b.factorization 2 := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

theorem integer_of_valuations (q : ℚ) (values : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) :
    ∃ z : ℤ, q = z := by
  refine ⟨q.num, ((Rat.den_eq_one_iff q).mp ?_).symm⟩
  by_contra h
  let p := q.den.minFac
  have hp : p.Prime := Nat.minFac_prime h
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ q.den := Nat.minFac_dvd _
  have hn : ¬ p ∣ q.num.natAbs := by
    intro hn
    have hf := Nat.dvd_gcd hn hd
    rw [q.reduced.gcd_eq_one, Nat.dvd_one] at hf
    exact hp.ne_one hf
  have hn0 := padicValNat.eq_zero_of_not_dvd hn
  have hd0 := one_le_padicValNat_of_dvd q.den_ne_zero hd
  have hv := values p hp
  change 0 ≤ (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) at hv
  omega

private theorem valuation_and_reduction :
    (∀ m : ℕ, padicValRat 2 (a (m+1)) = 2*((Nat.digits 2 m).sum : ℤ)-2) ∧
    (H1 → H2 → type_of% @OMA.S_oeis_a336982.main) := by
  let u (k : ℕ) := (Nat.centralBinom k).factorization 2

  have u_digits (k : ℕ) : u k = (Nat.digits 2 k).sum := by
    have hc : Nat.centralBinom k * k.factorial * k.factorial = (2*k).factorial := by
      simpa only [Nat.centralBinom, show 2*k-k=k by omega] using
        (Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega))
    have hv := congrArg (fun n : ℕ => n.factorization 2) hc
    change (Nat.centralBinom k * k.factorial * k.factorial).factorization 2 =
      (2*k).factorial.factorization 2 at hv
    rw [factor_mul (mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), factor_mul (Nat.centralBinom_ne_zero _)
      (Nat.factorial_ne_zero _), Nat.factorization_factorial_mul Nat.prime_two] at hv
    have hf := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
    simp only [Nat.reduceSub, one_mul] at hf
    have hs := Nat.digit_sum_le 2 k
    unfold u
    omega

  have u_step (k : ℕ) : (k+1).factorization 2 + u (k+1) = 1 + u k := by
    have hv := congrArg (fun n : ℕ => n.factorization 2) (Nat.succ_mul_centralBinom_succ k)
    change ((k+1) * Nat.centralBinom (k+1)).factorization 2 =
      (2*(2*k+1)*Nat.centralBinom k).factorization 2 at hv
    rw [factor_mul (by omega) (Nat.centralBinom_ne_zero _),
      factor_mul (by positivity) (Nat.centralBinom_ne_zero _), factor_mul (by decide) (by omega),
      Nat.prime_two.factorization_self,
      show (2*k+1).factorization 2 = 0 by
        rw [Nat.factorization_def _ Nat.prime_two]
        exact padicValNat.eq_zero_of_not_dvd (by omega)] at hv
    simpa [u] using hv

  have u_shift (m j : ℕ) : u (m+j) ≤ u m + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := u_step (m+j)
      change u (m+j+1) ≤ u m + (j+1)
      omega

  let ExactPower (e : ℕ) (z : ℤ) : Prop := 2^e ∣ z ∧ ¬ (2:ℤ)^(e+1) ∣ z

  have exact_iff (e : ℕ) (z : ℤ) :
      ExactPower e z ↔ z ≠ 0 ∧ padicValInt 2 z = e := by
    simp only [ExactPower, ← show ((2 : ℕ) : ℤ) = 2 from rfl, padicValInt_dvd_iff]
    omega

  have central_exact (k : ℕ) : ExactPower (u k) (Nat.centralBinom k) := by
    rw [exact_iff, padicValInt.of_nat]
    dsimp only [u]
    rw [Nat.factorization_def _ Nat.prime_two]
    exact ⟨by exact_mod_cast Nat.centralBinom_ne_zero k, rfl⟩

  have exact_mul {e f : ℕ} {a b : ℤ} (ha : ExactPower e a) (hb : ExactPower f b) :
      ExactPower (e+f) (a*b) := by
    rw [exact_iff] at ha hb ⊢
    exact ⟨mul_ne_zero ha.1 hb.1, by rw [padicValInt.mul ha.1 hb.1, ha.2, hb.2]⟩

  have exact_add_large {e : ℕ} {a b : ℤ} (ha : ExactPower e a) (hb : (2:ℤ)^(e+1) ∣ b) :
      ExactPower e (a+b) := by
    refine ⟨dvd_add ha.1 ((pow_dvd_pow (2:ℤ) (Nat.le_succ e)).trans hb), ?_⟩
    intro h
    exact ha.2 (by simpa only [add_sub_cancel_right] using dvd_sub h hb)

  have odd_exact {z : ℤ} (h : Odd z) : ExactPower 0 z := by
    obtain ⟨w,hw⟩ := h
    refine ⟨by simp, ?_⟩
    simp only [zero_add, pow_one]
    omega

  have trinomial_exact (k : ℕ) (b : ℤ) (hb : 4 ∣ b-18) :
      ExactPower (u k) (T k b 81) := by
    let term (j : ℕ) : ℤ :=
      (k.choose j : ℤ) * (b-18)^j * 9^(k-j) * (Nat.centralBinom (k-j) : ℤ)
    rw [expansion]
    change ExactPower (u k) (∑ j ∈ Finset.range (k+1), term j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
    apply exact_add_large
    · simpa [term] using exact_mul (odd_exact ((show Odd (9:ℤ) by decide).pow (n:=k))) (central_exact k)
    · apply Finset.dvd_sum
      intro j hj
      obtain ⟨hj0,hjr⟩ := Finset.mem_erase.mp hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
      have hbase : (2:ℤ)^(2*j) ∣ (b-18)^j := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (by simpa using hb) _
      have hdiv := mul_dvd_mul hbase (central_exact (k-j)).1
      rw [← pow_add] at hdiv
      have hle := u_shift (k-j) j
      rw [Nat.sub_add_cancel hjk] at hle
      have hsmall := (pow_dvd_pow (2:ℤ) (show u k+1 ≤ 2*j+u (k-j) by omega)).trans hdiv
      obtain ⟨q,hq⟩ := hsmall
      use (k.choose j : ℤ)*9^(k-j)*q
      change (k.choose j : ℤ) * (b-18)^j * 9^(k-j) * (Nat.centralBinom (k-j) : ℤ) = _
      calc
        _ = (k.choose j : ℤ)*9^(k-j)*((b-18)^j * (Nat.centralBinom (k-j) : ℤ)) := by ring
        _ = _ := by rw [hq]; ring

  let weight (k : ℕ) : ℤ :=
    (540*(k:ℤ)+137) * k.centralBinom * T k 2 81 * T k 14 81

  let numerator (m : ℕ) : ℤ :=
    ∑ k ∈ Finset.range (m+1), 3136^(m-k)*weight k

  have weight_exact (k : ℕ) : ExactPower (3*u k) (weight k) := by
    have hodd : Odd (540*(k:ℤ)+137) := ⟨270*k+68,by ring⟩
    have h := exact_mul (exact_mul (exact_mul (odd_exact hodd) (central_exact k))
      (trinomial_exact k 2 (by decide))) (trinomial_exact k 14 (by decide))
    convert h using 1 <;> first | unfold weight; rfl | omega

  have numerator_rec (m : ℕ) : numerator (m+1) = 3136*numerator m + weight (m+1) := by
    unfold numerator
    rw [Finset.sum_range_succ, Finset.mul_sum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hle := Finset.mem_range.mp hk
    rw [show m+1-k = m-k+1 by omega, pow_succ]
    ring

  have numerator_exact (m : ℕ) : ExactPower (3*u m) (numerator m) := by
    induction m with
    | zero => simpa [numerator] using weight_exact 0
    | succ m ih =>
      rw [numerator_rec, add_comm (3136*numerator m) (weight (m+1))]
      apply exact_add_large (weight_exact _)
      have h := exact_mul (show ExactPower 6 (3136:ℤ) by unfold ExactPower; decide) ih
      have hs := u_step m
      exact (pow_dvd_pow (2:ℤ) (show 3*u (m+1)+1 ≤ 6+3*u m by omega)).trans h.1

  let denominator (m : ℕ) : ℤ := 2*((m:ℤ)+1)*(m+1).centralBinom

  have denominator_exact (m : ℕ) : ExactPower (2+u m) (denominator m) := by
    have he := Nat.succ_mul_centralBinom_succ m
    have he' : ((m:ℤ)+1) * ↑(m+1).centralBinom = 2*(2*(m:ℤ)+1)*↑m.centralBinom := by
      exact_mod_cast he
    have hd : denominator m = (4 * (2*(m:ℤ)+1)) * ↑m.centralBinom := by
      unfold denominator
      rw [mul_assoc, he']
      ring
    rw [hd]
    have hodd : Odd (2*(m:ℤ)+1) := ⟨m,rfl⟩
    simpa using exact_mul (exact_mul (show ExactPower 2 (4:ℤ) by unfold ExactPower; decide) (odd_exact hodd)) (central_exact m)

  have ratio (m : ℕ) : a (m+1) = (numerator m : ℚ)/(denominator m : ℚ) := by
    unfold a numerator denominator weight Nat.centralBinom
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring

  have valuation (m : ℕ) : padicValRat 2 (a (m+1)) = 2*(u m : ℤ)-2 := by
    have hn := (exact_iff _ _).mp (numerator_exact m)
    have hd := (exact_iff _ _).mp (denominator_exact m)
    rw [ratio, padicValRat.div (by exact_mod_cast hn.1) (by exact_mod_cast hd.1),
      padicValRat.of_int, padicValRat.of_int, hn.2, hd.2]
    push_cast
    ring

  have u_pos {m : ℕ} (hm : 0 < m) : 0 < u m :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.centralBinom_ne_zero m)
      (Nat.two_dvd_centralBinom_of_one_le hm)

  have u_split {m : ℕ} (hp : 0 < m) : u m = m%2 + u (m/2) := by
    rw [u_digits, Nat.digits_of_two_le_of_pos (by decide) hp, List.sum_cons, u_digits]

  have u_pow (k : ℕ) : u (2^k) = 1 := by
    induction k with
    | zero => rw [u_digits]; norm_num [Nat.digits_of_lt]
    | succ k ih =>
      rw [pow_succ, u_split (by positivity)]
      simp [ih]

  have u_one_iff (m : ℕ) : u m = 1 ↔ ∃ k : ℕ, m = 2^k := by
    constructor
    · induction m using Nat.strong_induction_on with
      | h m ih =>
        intro he
        by_cases hm : m = 0
        · subst m; simp [u] at he
        have hl : m/2 < m := by omega
        have hh := u_split (by omega : 0 < m)
        by_cases hpar : m%2 = 0
        · obtain ⟨k,hk⟩ := ih (m/2) hl (by omega)
          exact ⟨k+1, by rw [pow_succ, ← hk]; omega⟩
        · have hz : m/2 = 0 := by
            by_contra h
            have hh' := u_pos (by omega : 0 < m/2)
            omega
          exact ⟨0,by simp; omega⟩
    · rintro ⟨k,rfl⟩; exact u_pow k

  have odd_iff_zero {z : ℤ} (hz : z ≠ 0) : Odd z ↔ padicValInt 2 z = 0 := by
    constructor
    · exact fun ho => ((exact_iff _ _).mp (odd_exact ho)).2
    · intro hv
      have hno : ¬ (2:ℤ) ∣ z := by
        simpa only [zero_add, pow_one] using ((exact_iff 0 z).mpr ⟨hz,hv⟩).2
      exact ⟨z/2,by omega⟩

  have from_odd_primes
      (seven : ∀ m : ℕ, 0 < m → padicValInt 7 (denominator m) ≤ padicValInt 7 (numerator m))
      (others : ∀ m : ℕ, 0 < m → ∀ p : ℕ, p.Prime → 2 < p → p ≠ 7 →
        p ∣ (denominator m).natAbs → padicValInt p (denominator m) ≤ padicValInt p (numerator m)) :
      ∀ n : ℕ, 1 < n → ∃ z : ℤ, a n = z ∧ (Odd z ↔ ∃ k : ℕ, n = 2^k+1) := by
    rintro (_|m) hn
    · omega
    have hm : 0 < m := by omega
    have n_ne := ((exact_iff _ _).mp (numerator_exact m)).1
    have d_ne := ((exact_iff _ _).mp (denominator_exact m)).1
    have n_rat : (numerator m : ℚ) ≠ 0 := by exact_mod_cast n_ne
    have d_rat : (denominator m : ℚ) ≠ 0 := by exact_mod_cast d_ne
    obtain ⟨z,hz⟩ := integer_of_valuations (a (m+1)) (by
      intro p hp
      by_cases h2 : p = 2
      · subst p
        rw [valuation]
        have hu := u_pos hm
        omega
      · let : Fact p.Prime := ⟨hp⟩
        rw [ratio, padicValRat.div n_rat d_rat, padicValRat.of_int, padicValRat.of_int]
        apply sub_nonneg.mpr
        apply Int.ofNat_le.mpr
        by_cases h7 : p = 7
        · subst p; exact seven m hm
        · by_cases hdvd : p ∣ (denominator m).natAbs
          · exact others m hm p hp (by have h := hp.two_le; omega) h7 hdvd
          · change padicValNat p (denominator m).natAbs ≤ _
            rw [padicValNat.eq_zero_of_not_dvd hdvd]
            exact Nat.zero_le _)
    have zn : z ≠ 0 := by
      intro zh
      have zq : (z:ℚ) = 0 := by simp [zh]
      rw [ratio] at hz
      exact div_ne_zero n_rat d_rat (hz.trans zq)
    refine ⟨z,hz,?_⟩
    have hv := valuation m
    rw [hz, padicValRat.of_int] at hv
    rw [odd_iff_zero zn]
    constructor
    · intro h0
      obtain ⟨k,hk⟩ := (u_one_iff m).mp (by omega)
      exact ⟨k,by omega⟩
    · rintro ⟨k,hk⟩
      have hu := (u_one_iff m).mpr ⟨k,by omega⟩
      omega

  refine ⟨?_, from_odd_primes⟩
  intro m
  rw [valuation, u_digits]

/-- Exact two-adic valuation, including the initial index n=1. -/
theorem valuation (m : ℕ) :
    padicValRat 2 (a (m+1)) = 2*((Nat.digits 2 m).sum : ℤ)-2 :=
  valuation_and_reduction.1 m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336982.main :=
  valuation_and_reduction.2

end OMA.R_oeis_a336982_R1
