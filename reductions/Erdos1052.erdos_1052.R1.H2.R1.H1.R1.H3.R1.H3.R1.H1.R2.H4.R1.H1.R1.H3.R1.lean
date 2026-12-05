import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H1.R1.H3
-- Credit: @i-kacba

/-!
The sparse kernel with a small source of 3, reworked with sharper Graham weights at 13 and 7
(pressure_bound of the parent reduction takes the weights as input). The source w of 3 is simple
and 2 mod 3, so it is q by the uniqueness clause, and every other simple prime except 3 is 1 mod 3.
A simple parent of 13 other than q is 25 mod 78 and not 25, hence at least 103 (and q below 113
is not a parent of 13: that would force q = 77); a simple parent of 7 other than q is 13, or is
13 mod 42 and not 13 or 55, hence at least 97. So the weights 56/51 at 13 and 64/51 at 7 hold,
and for 29 <= q < 113 the weight (4/3)(30/28) at 3 gives
  1025/1024 * (4/3)(15/14) * (64/51)(16/15)(64/63) * 2048/2047 * 56/55 < 2,
which settles the sources 29, 41, 47, 59, 83 and 101. The two hypotheses are the remaining
sources: q = 5, and q = 11 or 23 (17 is excluded by q % 9 /= 8).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H1_R1_H3_R1

set_option maxHeartbeats 1000000 in
/-- Pressure bound with weights 56/51 at 13 and 64/51 at 7 when q, the only simple source of 3,
lies in [29, 113): a sparse admissible core (product at most 56/55) forces a binary exponent at
most 9. -/
private theorem sparse_mid_band {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55)
    (hq29 : 29 ≤ q) (hq113 : q < 113) (hqp : q.Prime) (hq3 : q % 3 = 2)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, rfl⟩
  have hq1 : (29 : ℚ) ≤ q := by exact_mod_cast hq29
  have hw1 : w ≤ 15 / 14 := by
    rw [hw, div_le_iff₀ (by linarith)]
    linarith
  have hw0 : 1 ≤ w := by
    rw [hw, le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * w else
      if p = 7 then 64 / 51 else if p = 13 then 56 / 51 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * w := by rw [hβ, if_pos rfl]
  have b7 : β 7 = 64 / 51 := by
    rw [hβ, if_neg (by decide : (7 : ℕ) ≠ 3), if_pos rfl]
  have b13 : β 13 = 56 / 51 := by
    rw [hβ, if_neg (by decide : (13 : ℕ) ≠ 3), if_neg (by decide : (13 : ℕ) ≠ 7), if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → p ≠ 13 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h7 h13 => by rw [hβ, if_neg h3, if_neg h7, if_neg h13]
  have bq : β q = w := by rw [bgen q (by omega) (by omega) (by omega), hw]
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp _ _
    by_cases h3 : p = 3
    · rw [h3, b3]
      constructor
      · norm_num
        linarith
      · norm_num
        linarith
    · by_cases h7 : p = 7
      · rw [h7, b7]
        norm_num
      · by_cases h13 : p = 13
        · rw [h13, b13]
          norm_num
        · rw [bgen p h3 h7 h13]
          exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
            (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩
  have h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp hp2 hpS c _ _ _ hcp hne
    have hpe : n.factorization p = 1 := hs p hp hp2 hpS
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpodd : p % 2 = 1 := by
      rcases hpprime.eq_two_or_odd with he | ho
      · exact (hp2 he).elim
      · omega
    -- a simple prime other than 3 and q is 1 mod 3
    have hpmod3 : p ≠ 3 → p ≠ q → p % 3 = 1 := fun hp3 hpq => by
      have hn2 : p % 3 ≠ 2 := fun h => hpq (huniq p hp h (by rw [hpe]))
      have hn0' : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
        hpprime).mp (Nat.dvd_of_mod_eq_zero h)).symm
      omega
    by_cases h3 : c = 3
    · rw [h3] at hcp ⊢
      have hpq : p = q := huniq p hp (by omega) (by rw [hpe])
      rw [hpq, bq, b3]
      norm_num
    · by_cases h7 : c = 7
      · rw [h7] at hcp
        rw [h7, b7]
        by_cases hpq : p = q
        · rw [hpq, bq]
          norm_num
          linarith
        · by_cases hp13 : p = 13
          · rw [hp13, b13]
            norm_num
          · have hp3 : p ≠ 3 := by
              rintro rfl
              omega
            have hm3 := hpmod3 hp3 hpq
            have hp55 : p ≠ 55 := fun h => by
              rw [h] at hpprime
              norm_num at hpprime
            -- p = 13 modulo 42, and the next prime of that class is 97.
            have hp97 : 97 ≤ p := by omega
            have hp97q : (97 : ℚ) ≤ p := by exact_mod_cast hp97
            have hβp : β p ≤ 49 / 48 := (hB p hp hp2 hpS).2.trans (by
              rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
              linarith)
            norm_num
            linarith
      · by_cases h13 : c = 13
        · rw [h13] at hcp
          rw [h13, b13]
          by_cases hpq : p = q
          · -- 13 | q + 1 with q = 2 mod 3 and q < 113 forces q = 77, which is not prime.
            exfalso
            rw [hpq] at hcp hpodd
            have h77 : q = 77 := by omega
            rw [h77] at hqp
            norm_num at hqp
          · have hp3 : p ≠ 3 := by
              rintro rfl
              omega
            have hm3 := hpmod3 hp3 hpq
            have hp25 : p ≠ 25 := fun h => by
              rw [h] at hpprime
              norm_num at hpprime
            -- p = 25 modulo 78, and the next prime of that class is 103.
            have hp103 : 103 ≤ p := by omega
            have hp103q : (103 : ℚ) ≤ p := by exact_mod_cast hp103
            have hβp : β p ≤ 52 / 51 := (hB p hp hp2 hpS).2.trans (by
              rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
              linarith)
            norm_num
            linarith
        · exact absurd (bgen c h3 h7 h13) hne
  have key := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H1_R1.pressure_bound hn hS hbig hm β hB h4 (by
    rw [b3, b7, b31, b127]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hw1 hΛ0, mul_nonneg hΛ0 (by linarith : (0 : ℚ) ≤ w)]


-- The source of 3 is 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w = 5) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧ q ≠ 65537) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    ((65537 ∣ padicValNat 2 n ∧ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (¬ 65537 ∣ padicValNat 2 n ∧ ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 65537 ∧ 65537 ∣ 1 + p ^ n.factorization p)) →
    padicValNat 2 n ≤ A

-- The source of 3 is 11 or 23.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ (w = 11 ∨ w = 23)) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧ q ≠ 65537) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    ((65537 ∣ padicValNat 2 n ∧ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (¬ 65537 ∣ padicValNat 2 n ∧ ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 65537 ∧ 65537 ∣ 1 + p ^ n.factorization p)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max (max A1 A2) 9, ?_⟩
  intro n hn S hS hcard hadm hΛ hw h3 hev hq t0 t1 t2 t3 t4 t5
  obtain ⟨w, hwp, hw2, hwS, hw3, hw113⟩ := hw
  have hn0 : n ≠ 0 := hn.2.ne'
  have hwe : n.factorization w = 1 := by
    have hwpr := Nat.prime_of_mem_primeFactors hwp
    have hpos : 0 < n.factorization w :=
      hwpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hwp)
    have hlt : ¬ 2 ≤ n.factorization w := fun h =>
      hwS ((hS w).mpr ⟨hwpr, hw2, (hwpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨q, hqfacts⟩ := hq
  have hwq : w = q := hqfacts.2.2.2.2.1 w hwp (by omega) (by rw [hwe])
  have hq3 : q % 3 = 2 := hqfacts.2.1
  have hq9 : q % 9 ≠ 8 := hqfacts.2.2.1
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqfacts.1
  by_cases hq29 : 29 ≤ q
  · exact (sparse_mid_band hn hS hadm hΛ hq29 (by omega) hqp hq3 hqfacts.2.2.2.2.1).trans
      (le_max_right _ _)
  · have hq2 : q ≠ 2 := fun h => hw2 (hwq.trans h)
    have hodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · exact (hq2 h).elim
      · exact h
    by_cases hq5 : q = 5
    · exact (hA1 n hn S hS hcard hadm hΛ ⟨w, hwp, hw2, hwS, hw3, hwq.trans hq5⟩ h3 hev
        ⟨q, hqfacts⟩ t0 t1 t2 t3 t4 t5).trans ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn S hS hcard hadm hΛ ⟨w, hwp, hw2, hwS, hw3, by omega⟩ h3 hev
        ⟨q, hqfacts⟩ t0 t1 t2 t3 t4 t5).trans ((le_max_right A1 A2).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H1_R1_H3_R1
