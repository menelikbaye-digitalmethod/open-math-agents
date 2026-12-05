import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R3_H2_R3

theorem dz_lbF (n k : ℕ) (hn : n ≠ 0) (h : 2 ^ k ∣ n) : k ≤ n.factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp h

theorem dz_twoDvdOddPrime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : 2 ^ 1 ∣ 1 + p := by
  have := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  rw [pow_one]; omega

theorem dz_fac2pow (a c : ℕ) (hc : Odd c) : (2 * (2 ^ a * c)).factorization 2 = a + 1 := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  rw [Nat.factorization_mul two_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0),
    Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0, Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat]
  omega

theorem dz_keyF (U c a : ℕ) (S : Finset ℕ) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (h : U * ∏ p ∈ S, (1 + p) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    U.factorization 2 + (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hP : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hQ : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hR : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0)
  have hU : U ≠ 0 := by
    rintro rfl; rw [zero_mul] at h; exact mul_ne_zero hR hP h.symm
  have e2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (hS p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp hd).symm
  have := congrArg (fun n => n.factorization 2) h
  rw [Nat.factorization_mul hU hQ, Nat.factorization_mul hR hP, Finsupp.add_apply,
    Finsupp.add_apply, e2, dz_fac2pow a c hc] at this
  omega

theorem dz_keyS (U c a : ℕ) (S : Finset ℕ) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (h : U * ∏ p ∈ S, (1 + p) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    U.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
  have := dz_keyF U c a S hc hS h
  rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at this
  exact this

theorem dz_hSof (c a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
  intro p hp
  refine ⟨(hS p hp).1, ?_⟩
  rintro rfl
  exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)

theorem dz_cardLe (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  exact dz_lbF _ 1 (by omega) (dz_twoDvdOddPrime p (hS p hp).1 (hS p hp).2)

theorem dz_fac2a (a c : ℕ) (hc : Odd c) : (2 ^ a * c).factorization 2 = a := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have := dz_fac2pow a c hc
  rw [Nat.factorization_mul two_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at this
  omega

theorem dz_dvdU (a c : ℕ) (hc : Odd c) (ha : 1 ≤ a) :
    2 ^ a + 1 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hb : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb⟩
  have hd1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
  simp only [dz_fac2a a c hc] at hd1
  rw [add_comm]; exact hd1

theorem dz_prodO (T : Finset ℕ) : ordCompl[2] (∏ q ∈ T, (1 + q)) = ∏ q ∈ T, ordCompl[2] (1 + q) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Nat.ordCompl_mul, ih]

theorem dz_g16 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) → 2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
  intro c a S hc ha hS h
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hb : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have hfa : (2 ^ a * c).factorization 2 = a := by
    have := dz_fac2pow a c hc
    rw [Nat.factorization_mul two_ne_zero hb, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at this
    omega
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb⟩
  have hd1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
  simp only [hfa] at hd1
  have hd2 : 2 ^ a + 1 ∣ (c * ∏ p ∈ S, p) * 2 ^ (a + 1) := by
    have : (c * ∏ p ∈ S, p) * 2 ^ (a + 1) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [this, ← h, add_comm]
    exact dvd_mul_of_dvd_left hd1 _
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  exact hcop.dvd_of_dvd_mul_right hd2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R3_H2_R3.H2 := dz_g16
