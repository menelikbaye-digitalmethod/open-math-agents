import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R3.H1.R1.H1
Credit: @defvs

The simple prime q supplying 7933 has 1 + q = 7933 * 2^t.  PROVED BELOW (find_donor):
  * t >= 3, since q = 7932, 15865 = 5 * 3173, 31731 = 3 * 10577 are not prime, so q = 7 mod 8;
  * then 2 is a square mod q and q / 2 is odd (Euler criterion), so q never divides 1 + 2^a;
  * q does not divide 1 + q^e, so by prod_eq_two_mul q divides 1 + r^e for an odd prime r != q
    with r^e || n;
  * q = 3 mod 4, so -1 is not a square mod q, hence the exponent e of that donor r is odd.
The two hypotheses split on that exponent: e = 1 (a simple donor) or e >= 3 odd (a repeated
donor, then r is a non-simple prime, r in S).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1

/-- The prime q = 7933 * 2^t - 1 has a simple odd donor r: q divides 1 + r. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q = 1 ∧ (∃ t, 1 + q = 7933 * 2 ^ t) ∧
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ n.factorization r = 1 ∧ q ∣ 1 + r) →
    padicValNat 2 n ≤ A

/-- The prime q = 7933 * 2^t - 1 has an odd donor r with odd exponent e >= 3: q divides 1 + r^e. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ n.factorization q = 1 ∧ (∃ t, 1 + q = 7933 * 2 ^ t) ∧
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ 3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧
        q ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem q_mod_eight {q t : ℕ} (hq : q.Prime) (ht : 1 + q = 7933 * 2 ^ t) : q % 8 = 7 := by
  rcases t with _ | _ | _ | t
  · have h0 : q = 7932 := by norm_num at ht; omega
    subst h0
    norm_num at hq
  · have h0 : q = 15865 := by norm_num at ht; omega
    subst h0
    norm_num at hq
  · have h0 : q = 31731 := by norm_num at ht; omega
    subst h0
    norm_num at hq
  · rw [pow_succ, pow_succ, pow_succ] at ht
    omega

theorem two_ne_zero_mod {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h')

theorem not_dvd_one_add_two_pow {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 7) (a : ℕ) :
    ¬ q ∣ 1 + 2 ^ a := by
  intro hd
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_mod hq2
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h8)
  have he : (2 : ZMod q) ^ (q / 2) = 1 := (ZMod.euler_criterion q h2ne).mp hsq
  have hodd : Odd (q / 2) := ⟨q / 8 * 2 + 1, by omega⟩
  have h' : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h'
  have hm : (2 : ZMod q) ^ a = -1 := by linear_combination h'
  have h1 : ((2 : ZMod q) ^ a) ^ (q / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
  rw [hm, hodd.neg_one_pow] at h1
  have h3 : (2 : ZMod q) = 0 := by linear_combination -h1
  exact h2ne h3

theorem odd_exponent {q r e : ℕ} (hq : q.Prime) (h8 : q % 8 = 7) (hd : q ∣ 1 + r ^ e) : Odd e := by
  have : Fact q.Prime := ⟨hq⟩
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ho
  · exfalso
    have h' : ((1 + r ^ (k + k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h'
    have hsq : IsSquare (-1 : ZMod q) := ⟨(r : ZMod q) ^ k, by rw [← pow_add]; linear_combination -h'⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) (by omega)
  · exact ho

theorem find_donor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hqn : q ∣ n)
    (h8 : q % 8 = 7) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ Odd (n.factorization r) ∧
      q ∣ 1 + r ^ n.factorization r := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Dvd.dvd.mul_left hqn 2
  obtain ⟨r, hr, hrd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hq) _).mp hd
  refine ⟨r, hr, ?_, ?_, odd_exponent hq h8 hrd, hrd⟩
  · rintro rfl
    exact not_dvd_one_add_two_pow hq h8 _ hrd
  · rintro rfl
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hr).2.2
    have hpos : 0 < n.factorization r := hq.factorization_pos_of_dvd hn0 hqn
    have h1 : r ∣ r ^ n.factorization r := dvd_pow_self r hpos.ne'
    have h2 : r ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hrd)
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)

theorem odd_lt_three {e : ℕ} (h : Odd e) (hl : e < 3) : e = 1 := by
  obtain ⟨k, rfl⟩ := h
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48 hthin
    h8191 h7933 hdonor
  obtain ⟨q, hq, hne, he, hdiv, t, ht⟩ := hdonor
  have hqt : 1 + q = 7933 * 2 ^ t := by
    rw [← ht, Nat.mul_div_cancel' hdiv]
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨r, hr, hr2, hrq, hodd, hrd⟩ := find_donor hn hqp hqn (q_mod_eight hqp hqt)
  rcases Nat.lt_or_ge (n.factorization r) 3 with hlt | hge
  · have hr1 : n.factorization r = 1 := odd_lt_three hodd hlt
    have hrd' : q ∣ 1 + r := by
      rw [hr1, pow_one] at hrd
      exact hrd
    exact (hA n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48
      hthin h8191 h7933 ⟨q, hq, hne, he, ⟨t, hqt⟩, r, hr, hr2, hrq, hr1, hrd'⟩).trans
      (le_max_left _ _)
  · exact (hB n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h3967 h48
      hthin h8191 h7933 ⟨q, hq, hne, he, ⟨t, hqt⟩, r, hr, hr2, hrq, hge, hodd, hrd⟩).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1
