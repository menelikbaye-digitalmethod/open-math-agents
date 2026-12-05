import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

/-!
Reduction for the fixed-supplier branch (H2) of the e = 4, even-a problem in Erdos 1052.
For any fixed supplier q < 4194305 with 3 dividing q + 1, unconditionally forces
padicValNat 2 n % 4 = 2, restricts q mod 18 to {5, 11} and v5(q + 1) <= 2,
forces odd prime factors of q + 1 outside {2, 3, 5} to be squarefree 1 mod 3 primes
dividing n outside {79, 157, 313}, enforces {3, 79, 157, 313} dividing n,
and bounds the remaining 5-adic valuation outside {2, 5, 79} by at most 2.
Splits into H1 (q + 1 smooth on {2, 3, 5}), H2 (q + 1 has a prime factor outside {2, 3, 5}),
and H3 (q >= 4194305).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK54 kill_v5 setup)

-- H1: q < 4194305 and q + 1 has no prime factors outside {2, 3, 5}.
def H1 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → q < 4194305 →
    (q % 18 = 5 ∨ q % 18 = 11) → (q + 1).factorization 5 ≤ 2 →
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ)) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    q ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

-- H2: q < 4194305 and q + 1 has an odd prime factor outside {2, 3, 5}.
def H2 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → q < 4194305 →
    (q % 18 = 5 ∨ q % 18 = 11) → (q + 1).factorization 5 ≤ 2 →
    (∃ c : ℕ, c.Prime ∧ c ∣ q + 1 ∧ c ∉ ({2, 3, 5} : Finset ℕ)) →
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∉ ({2, 3, 5} : Finset ℕ) →
      c % 3 = 1 ∧ ¬ c ^ 2 ∣ q + 1 ∧ c ∉ ({79, 157, 313} : Finset ℕ)) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    q ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∉ ({2, 3, 5} : Finset ℕ) → c ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

-- H3: q >= 4194305.
def H3 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 4194305 ≤ q →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    q ∣ n → padicValNat 2 n ≤ A

theorem fermat_witness {m : ℕ} (hm : 4 ∣ m) (hm0 : m ≠ 0) :
    ∃ t u z k : ℕ, 2 ≤ t ∧ Odd u ∧ m = 2 ^ t * u ∧
      z.Prime ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber t ∧
      z = k * 2 ^ (t + 2) + 1 ∧ z ∣ 2 ^ m + 1 := by
  obtain ⟨t, u, hu, ht⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have ht2 : 2 ≤ t := by
    by_contra! hlt
    obtain ⟨v, hv⟩ := hu
    rw [ht, hv] at hm
    interval_cases t <;> norm_num at hm <;> omega
  have hmod : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow := h4.pow (2 ^ s)
    change (2 ^ (2 ^ (s + 1)) + 1) % 3 = 2
    rw [pow_succ', pow_mul]
    change (4 ^ (2 ^ s) + 1) % 3 = 2
    change 4 ^ (2 ^ s) + 1 ≡ 2 [MOD 3]
    simpa using hpow.add_right 1
  obtain ⟨z, hz, hzd, hz3⟩ := exists_prime_mod3 _ hmod
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hz hzd
  refine ⟨t, u, z, k, ht2, hu, ht, hz, hz3, hzd, hk, hzd.trans ?_⟩
  simpa [Nat.fermatNumber, ht, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1

theorem exact_power_class {t u m : ℕ} (hu : Odd u) (hm : m = 2 ^ t * u) :
    m % 2 ^ (t + 1) = 2 ^ t := by
  obtain ⟨v, rfl⟩ := hu
  rw [hm, pow_succ, Nat.mul_mod_mul_left]
  simp

theorem m_mod_four_eq_two {m q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm128 : 128 ≤ m) (hEven : Even m)
    (hr : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      m % 2 ^ (r + 1) ≠ 2 ^ r)
    (hqP : q ∈ P) (hq3 : 3 ∣ q + 1) (hqlt : q < 4194305) :
    m % 4 = 2 := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP hK54 E
  by_contra hnot2
  obtain ⟨h2m, _⟩ := hEven
  have hm4 : 4 ∣ m := by omega
  obtain ⟨t, u, p, k, ht2, hu, hmu, hp, hp3, _, hk, hpd⟩ := fermat_witness hm4 (by omega)
  have hcls := exact_power_class hu hmu
  have ht20 : 20 ≤ t := by
    by_contra! hlt
    interval_cases t <;> exact hr _ (by decide) hcls
  have hk0 : 0 < k := by
    by_contra! h0
    have hkzero : k = 0 := by omega
    rw [hkzero, zero_mul, zero_add] at hk
    exact hp.ne_one hk
  have hpow22 : 4194304 ≤ 2 ^ (t + 2) := by
    have : 2 ^ 22 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    exact this
  have hmul : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := Nat.le_mul_of_pos_left _ hk0
  have hp_ge : 4194305 ≤ p := by omega
  have hpP : p ∈ P := S2 p hp (by omega) (by simp; omega) hpd
  have hpq : p = q := S3 3 Nat.prime_three (by decide) (by decide) p hpP q hqP (by omega) hq3
  omega

theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
  rw [hk, pow_add, pow_mul]
  have h1 : (2 ^ 4) ^ k ≡ 1 [MOD 5] := by
    have h16 : (2 ^ 4 : ℕ) ≡ 1 [MOD 5] := by decide
    simpa using h16.pow k
  have h1' : (2 ^ 4) ^ k % 5 = 1 := h1
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h1']
  decide

theorem core_invariants {m q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hqP : q ∈ P) (hq3 : 3 ∣ q + 1) :
    3 ∈ P ∧ 79 ∈ P ∧ 157 ∈ P ∧ 313 ∈ P ∧ (q % 18 = 5 ∨ q % 18 = 11) ∧
    (q + 1).factorization 5 ≤ 2 ∧
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∉ ({2, 3, 5} : Finset ℕ) →
      c % 3 = 1 ∧ c ∈ P ∧ ¬ c ^ 2 ∣ q + 1 ∧ c ∉ ({79, 157, 313} : Finset ℕ)) ∧
    (∀ p ∈ P, p ≠ q → p ≠ 3 → p % 3 = 1) ∧
    ∑ p ∈ P.erase 79, (p + 1).factorization 5 ≤ 2 := by
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP hK54 E
  have g3 := S1 3 Nat.prime_three (by decide) (by decide) q hqP hq3
  have g313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have g157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 g313 (by norm_num)
  have g79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 g157 (by norm_num)
  have hq_mod18 : q % 18 = 5 ∨ q % 18 = 11 := by
    have hq_not9 : ¬ 9 ∣ q + 1 := S6 3 Nat.prime_three (by decide) (by decide) q hqP
    have hq2 := (hP q hqP).2
    have hq_odd : q % 2 = 1 := by
      rcases (hP q hqP).1.eq_two_or_odd with h | h
      · exact absurd h hq2
      · exact h
    omega
  have hq3_ne : q ≠ 3 := fun h => by
    subst h
    norm_num at hq3
  have hq79_ne : q ≠ 79 := fun h => by
    subst h
    norm_num at hq3
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm4
  have hsum_le2 : ∑ p ∈ P.erase 79, (p + 1).factorization 5 ≤ 2 := by
    by_contra! hgt
    have hdvd_prod : 5 ^ ∑ p ∈ P.erase 79, (p + 1).factorization 5 ∣ ∏ p ∈ P.erase 79, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
        Nat.ordProj_dvd (p + 1) 5
    have hpow3 : 5 ^ 3 ∣ ∏ p ∈ P.erase 79, (p + 1) :=
      (pow_dvd_pow 5 (by omega : 3 ≤ ∑ p ∈ P.erase 79, (p + 1).factorization 5)).trans hdvd_prod
    have hsplit : ∏ p ∈ P, (p + 1) = (79 + 1) * ∏ p ∈ P.erase 79, (p + 1) :=
      (Finset.mul_prod_erase P (fun p => p + 1) g79).symm
    have hkill : 5 ^ 5 ∣ 5 * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      rw [hsplit]
      have h80 : 5 ∣ 79 + 1 := by decide
      calc 5 ^ 5 = 5 * 5 * 5 ^ 3 := by ring
        _ ∣ 5 * (79 + 1) * ∏ p ∈ P.erase 79, (p + 1) :=
          mul_dvd_mul (mul_dvd_mul_left 5 h80) hpow3
        _ = 5 * ((79 + 1) * ∏ p ∈ P.erase 79, (p + 1)) := by ring
        _ ∣ (1 + 5 ^ 4) * (5 * ((79 + 1) * ∏ p ∈ P.erase 79, (p + 1))) := dvd_mul_left _ _
        _ = 5 * (1 + 5 ^ 4) * ((79 + 1) * ∏ p ∈ P.erase 79, (p + 1)) := by ring
    exact kill_v5 hP h5 E h5m Finset.Subset.rfl hkill
  have hq_v5 : (q + 1).factorization 5 ≤ 2 := by
    have hmem : q ∈ P.erase 79 := Finset.mem_erase.mpr ⟨hq79_ne, hqP⟩
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans hsum_le2
  have hc_prop : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∉ ({2, 3, 5} : Finset ℕ) →
      c % 3 = 1 ∧ c ∈ P ∧ ¬ c ^ 2 ∣ q + 1 ∧ c ∉ ({79, 157, 313} : Finset ℕ) := by
    intro c hc hcd hc235
    have hc2 : c ≠ 2 := fun h => hc235 (by simp [h])
    have hc3 : c ≠ 3 := fun h => hc235 (by simp [h])
    have hc5 : c ≠ 5 := fun h => hc235 (by simp [h])
    have hc5' : c ∉ ({5} : Finset ℕ) := by simpa using hc5
    have hcP : c ∈ P := S1 c hc hc2 hc5' q hqP hcd
    have hc_mod3 : c % 3 = 1 := by
      have hm3 := Nat.mod_lt c (by decide : 0 < 3)
      have hne0 : c % 3 ≠ 0 := fun h =>
        hc3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hc).mp (Nat.dvd_of_mod_eq_zero h)).symm
      by_contra hne1
      have hc2' : c % 3 = 2 := by omega
      have hcq := S3 3 Nat.prime_three (by decide) (by decide) c hcP q hqP (by omega) hq3
      rw [hcq] at hcd
      have hq1 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp hcd
      exact (hP q hqP).1.not_dvd_one hq1
    have hcsq : ¬ c ^ 2 ∣ q + 1 := by
      rw [sq]
      exact S6 c hc hc2 hc5' q hqP
    have hc_not_chain : c ∉ ({79, 157, 313} : Finset ℕ) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hq157 := S3 79 (by norm_num) (by norm_num) (by decide) q hqP 157 g157 hcd (by norm_num)
        rw [hq157] at hq3
        norm_num at hq3
      · have hq313 := S3 157 (by norm_num) (by norm_num) (by decide) q hqP 313 g313 hcd (by norm_num)
        rw [hq313] at hq3
        norm_num at hq3
      · exact S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hcd
    exact ⟨hc_mod3, hcP, hcsq, hc_not_chain⟩
  have hp_mod3 : ∀ p ∈ P, p ≠ q → p ≠ 3 → p % 3 = 1 := by
    intro p hp hpq hp3
    have hm3 := Nat.mod_lt p (by decide : 0 < 3)
    have hne0 : p % 3 ≠ 0 := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    by_contra hne1
    have hp2 : p % 3 = 2 := by omega
    exact hpq (S3 3 Nat.prime_three (by decide) (by decide) p hp q hqP (by omega) hq3)
  exact ⟨g3, g79, g157, g313, hq_mod18, hq_v5, hc_prop, hp_mod3, hsum_le2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro hH1 hH2 hH3 q hq hq2 hq5 hq3
  by_cases hq_ge : 4194305 ≤ q
  · exact hH3 q hq hq2 hq5 hq3 hq_ge
  have hqlt : q < 4194305 := by omega
  by_cases hq_mod18 : q % 18 = 5 ∨ q % 18 = 11
  swap
  · refine ⟨0, fun n hn hs he hev h128 hr hqn => ?_⟩
    obtain ⟨hP, h5, E⟩ := setup hn hs
    rw [he] at E
    have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩,
        by simpa using hq5⟩
    have hm4 := m_mod_four_eq_two hP E h128 hev hr hqP hq3 hqlt
    exact absurd (core_invariants hP h5 E hm4 hqP hq3).2.2.2.2.1 hq_mod18
  by_cases hq_v5 : (q + 1).factorization 5 ≤ 2
  swap
  · refine ⟨0, fun n hn hs he hev h128 hr hqn => ?_⟩
    obtain ⟨hP, h5, E⟩ := setup hn hs
    rw [he] at E
    have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩,
        by simpa using hq5⟩
    have hm4 := m_mod_four_eq_two hP E h128 hev hr hqP hq3 hqlt
    exact absurd (core_invariants hP h5 E hm4 hqP hq3).2.2.2.2.2.1 hq_v5
  by_cases hsmooth : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ)
  · obtain ⟨A, hA⟩ := hH1 q hq hq2 hq5 hq3 hqlt hq_mod18 hq_v5 hsmooth
    refine ⟨A, fun n hn hs he hev h128 hr hqn => ?_⟩
    obtain ⟨hP, h5, E⟩ := setup hn hs
    rw [he] at E
    set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    have hqP : q ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩,
        by simpa using hq5⟩
    have hm4 := m_mod_four_eq_two hP E h128 hev hr hqP hq3 hqlt
    obtain ⟨g3, g79, g157, g313, -, -, -, hp_mod3, hsum⟩ := core_invariants hP h5 E hm4 hqP hq3
    have hdvdP : ∀ {r : ℕ}, r ∈ P → r ∣ n := fun hrP =>
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hrP).1)
    have hPe : ((n.primeFactors.erase 2).erase 5) = P := by
      ext x
      simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
      tauto
    rw [← hPe] at hsum
    exact hA n hn hs he hm4 h128 hqn (hdvdP g3) (hdvdP g79) (hdvdP g157) (hdvdP g313)
      (fun p hp hpn hpnot => by
        have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h => hpnot (by simp [h]), Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩,
          fun h => hpnot (by simp [Finset.mem_singleton.mp h])⟩
        exact hp_mod3 p hpP (fun h => hpnot (by simp [h])) (fun h => hpnot (by simp [h])))
      hsum
  · have hex : ∃ c : ℕ, c.Prime ∧ c ∣ q + 1 ∧ c ∉ ({2, 3, 5} : Finset ℕ) := by
      push Not at hsmooth
      exact hsmooth
    by_cases hc_all : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∉ ({2, 3, 5} : Finset ℕ) →
        c % 3 = 1 ∧ ¬ c ^ 2 ∣ q + 1 ∧ c ∉ ({79, 157, 313} : Finset ℕ)
    swap
    · refine ⟨0, fun n hn hs he hev h128 hr hqn => ?_⟩
      obtain ⟨hP, h5, E⟩ := setup hn hs
      rw [he] at E
      have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩,
          by simpa using hq5⟩
      have hm4 := m_mod_four_eq_two hP E h128 hev hr hqP hq3 hqlt
      have hc_inv := (core_invariants hP h5 E hm4 hqP hq3).2.2.2.2.2.2.1
      exact absurd (fun c hc hcd hc235 =>
        ⟨(hc_inv c hc hcd hc235).1, (hc_inv c hc hcd hc235).2.2.1, (hc_inv c hc hcd hc235).2.2.2⟩) hc_all
    · obtain ⟨A, hA⟩ := hH2 q hq hq2 hq5 hq3 hqlt hq_mod18 hq_v5 hex hc_all
      refine ⟨A, fun n hn hs he hev h128 hr hqn => ?_⟩
      obtain ⟨hP, h5, E⟩ := setup hn hs
      rw [he] at E
      set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
      have hqP : q ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩,
          by simpa using hq5⟩
      have hm4 := m_mod_four_eq_two hP E h128 hev hr hqP hq3 hqlt
      obtain ⟨g3, g79, g157, g313, -, -, hc_inv, hp_mod3, hsum⟩ :=
        core_invariants hP h5 E hm4 hqP hq3
      have hdvdP : ∀ {r : ℕ}, r ∈ P → r ∣ n := fun hrP =>
        Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hrP).1)
      have hPe : ((n.primeFactors.erase 2).erase 5) = P := by
        ext x
        simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
        tauto
      rw [← hPe] at hsum
      exact hA n hn hs he hm4 h128 hqn (hdvdP g3) (hdvdP g79) (hdvdP g157) (hdvdP g313)
        (fun c hc hcd hc235 => hdvdP (hc_inv c hc hcd hc235).2.1)
        (fun p hp hpn hpnot => by
          have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h => hpnot (by simp [h]), Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩,
            fun h => hpnot (by simp [Finset.mem_singleton.mp h])⟩
          exact hp_mod3 p hpP (fun h => hpnot (by simp [h])) (fun h => hpnot (by simp [h])))
        hsum

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1
