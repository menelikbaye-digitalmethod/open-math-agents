import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1

Credit: @cipherianable

Splits `R2.H1` (bounding the number of primes `p ≡ 1 (mod 12)` dividing `n` in the `3^5` branch)
by the 2-adic valuation of `m = padicValNat 2 n`, proving the forced core primes `61 ∣ n`, `31 ∣ n`,
Fermat-seed forced primes in the low even classes, prime-factor lower bounds on `m`, and
`2^20 ∣ m` in the high even class:

1. `H1` (`m` odd): proves `Odd m`, `61 ∣ n`, `31 ∣ n`,
   `(m.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4`, and every prime factor `p ∣ m`
   satisfies `p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ 258 ≤ p`.
2. `H2` (low even `m`: `m % 4 = 2`, `m % 8 = 4`, or `m % 16 = 8`): proves `61 ∣ n`, `31 ∣ n`,
   and in each class proves the Fermat-seed forced primes (`5 ∣ n`; `17 ∣ n`;
   `257 ∣ n ∧ 43 ∣ n ∧ 11 ∣ n`) together with sharp lower bounds on every odd prime factor `q ∣ m`
   (`q = 3 ∨ 131 ≤ q`; `67 ≤ q`; `37 ≤ q`).
3. `H3` (high even `m`): proves `1048576 ∣ m` (`2 ^ 20 ∣ m`), `61 ∣ n`, and `31 ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow
  one_add_pow_dvd_of_odd_mul)

private theorem core_and_seed_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) :
    61 ∣ n ∧ 31 ∣ n ∧
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) ∧
    (padicValNat 2 n % 8 = 4 → 17 ∣ n) ∧
    (padicValNat 2 n % 16 = 8 → 257 ∣ n ∧ 43 ∣ n ∧ 11 ∣ n) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3d : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hn0⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpos := hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : ¬ 2 ≤ n.factorization p := fun hge =>
      h3 ((hS p).mp ⟨hp', h2, (hp'.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨src, mem, _, _, _, _, core, _⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have dvd_of_P {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h61P : 61 ∈ P := core 61 (by norm_num) (by decide) (by decide) (by decide)
  have h31P : 31 ∈ P := src 31 (by norm_num) (by decide) (by decide) 61 h61P (by decide)
  refine ⟨dvd_of_P h61P, dvd_of_P h31P, ?_, ?_, ?_⟩
  · intro hm4
    have h5d : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [add_comm] using (by decide : 5 ∣ 1 + 2 ^ 2).trans (one_add_pow_dvd_of_odd_mul hm4)
    exact dvd_of_P (mem 5 (by norm_num) (by decide) (by decide) h5d)
  · intro hm8
    have h17d : 17 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [add_comm] using (by decide : 17 ∣ 1 + 2 ^ 4).trans (one_add_pow_dvd_of_odd_mul hm8)
    exact dvd_of_P (mem 17 (by norm_num) (by decide) (by decide) h17d)
  · intro hm16
    have h257d : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa [add_comm] using (by decide : 257 ∣ 1 + 2 ^ 8).trans (one_add_pow_dvd_of_odd_mul hm16)
    have h257P : 257 ∈ P := mem 257 (by norm_num) (by decide) (by decide) h257d
    have h43P : 43 ∈ P := src 43 (by norm_num) (by decide) (by decide) 257 h257P (by decide)
    have h11P : 11 ∈ P := src 11 (by norm_num) (by decide) (by decide) 43 h43P (by decide)
    exact ⟨dvd_of_P h257P, dvd_of_P h43P, dvd_of_P h11P⟩

private theorem mod_two_mul_of_two_pow {m t q : ℕ}
    (hmt : m % (2 * 2 ^ t) = 2 ^ t) (hq : Odd q) (hqm : q ∣ m) :
    m % (2 * (2 ^ t * q)) = 2 ^ t * q := by
  obtain ⟨a, ha⟩ : ∃ a, m = 2 ^ t * (2 * a + 1) := ⟨m / (2 * 2 ^ t), by
    have := Nat.div_add_mod m (2 * 2 ^ t); rw [hmt] at this; linarith⟩
  have hcop : Nat.Coprime q (2 ^ t) := (Nat.coprime_two_left.mpr hq).symm.pow_right t
  have hqd : q ∣ 2 * a + 1 := hcop.dvd_of_dvd_mul_left (ha ▸ hqm)
  obtain ⟨b, hb⟩ := hqd
  have hbo : Odd b := by
    rcases Nat.even_or_odd b with ⟨c, rfl⟩ | ho
    · have h2d : 2 ∣ 2 * a + 1 := hb ▸ dvd_mul_of_dvd_right ⟨c, by ring⟩ q
      omega
    · exact ho
  obtain ⟨c, rfl⟩ := hbo
  have hm_eq : m = (2 ^ t * q) * (2 * c + 1) := by rw [ha, hb]; ring
  rw [hm_eq]
  have hrew : (2 ^ t * q) * (2 * c + 1) = (2 * (2 ^ t * q)) * c + (2 ^ t * q) := by ring
  rw [hrew, Nat.mul_add_mod_self_left]
  have hqpos : 0 < q := by have := Nat.odd_iff.mp hq; omega
  exact Nat.mod_eq_of_lt (by
    have hpos : 0 < 2 ^ t * q := Nat.mul_pos (by positivity) hqpos
    omega)

private theorem exact_pow_mod {m t u : ℕ} (hu : Odd u) (hm : m = 2 ^ t * u) :
    m % (2 * 2 ^ t) = 2 ^ t := by
  obtain ⟨c, rfl⟩ := hu
  rw [hm]
  have hrew : 2 ^ t * (2 * c + 1) = (2 * 2 ^ t) * c + 2 ^ t := by ring
  rw [hrew, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by
    have hpos : 0 < 2 ^ t := by positivity
    omega)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    61 ∣ n → 31 ∣ n →
    Odd (padicValNat 2 n) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ (padicValNat 2 n).primeFactors,
      p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ 258 ≤ p) →
    (n.primeFactors.filter (fun p => p % 12 = 1)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    61 ∣ n → 31 ∣ n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n % 4 = 2 ∧ 5 ∣ n ∧
        ∀ q ∈ (padicValNat 2 n).primeFactors, q ≠ 2 → q = 3 ∨ 131 ≤ q) ∨
     (padicValNat 2 n % 8 = 4 ∧ 17 ∣ n ∧
        ∀ q ∈ (padicValNat 2 n).primeFactors, q ≠ 2 → 67 ≤ q) ∨
     (padicValNat 2 n % 16 = 8 ∧ 257 ∣ n ∧ 43 ∣ n ∧ 11 ∣ n ∧
        ∀ q ∈ (padicValNat 2 n).primeFactors, q ≠ 2 → 37 ≤ q)) →
    (n.primeFactors.filter (fun p => p % 12 = 1)).card ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    61 ∣ n → 31 ∣ n →
    1048576 ∣ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (n.primeFactors.filter (fun p => p % 12 = 1)).card ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hS he h262 hsmall hpow2 hodd4
  obtain ⟨h61, h31, h5_of_4, h17_of_8, h257_of_16⟩ := core_and_seed_facts hn hS he
  have hm0 : padicValNat 2 n ≠ 0 := by omega
  obtain ⟨t, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hmt : padicValNat 2 n % (2 * 2 ^ t) = 2 ^ t := exact_pow_mod hu hmu
  by_cases ht0 : t = 0
  · subst ht0
    have hm1 : padicValNat 2 n % 2 = 1 := by simpa using hmt
    have hodd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr hm1
    have hpf : ∀ p ∈ (padicValNat 2 n).primeFactors,
        p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) ∨ 258 ≤ p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        have := Nat.dvd_iff_mod_eq_zero.mp hpd
        omega
      by_contra! hnot
      obtain ⟨hnotin, hlt⟩ := hnot
      have hp10 : 10 ≤ p := by
        have h2le := hp'.two_le
        have hodd_p := hp'.odd_of_ne_two hp2
        have h3 : p ≠ 3 := fun h => hnotin (by simp [h])
        have h5 : p ≠ 5 := fun h => hnotin (by simp [h])
        have h7 : p ≠ 7 := fun h => hnotin (by simp [h])
        have h9 : p ≠ 9 := fun h => (by norm_num : ¬ Nat.Prime 9) (h ▸ hp')
        have := Nat.odd_iff.mp hodd_p
        omega
      have hnot1113 : p ∉ ({11, 13} : Finset ℕ) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact hnotin (by simp)
      have hmod := mod_two_mul_of_two_pow (t := 0) hmt (hp'.odd_of_ne_two hp2) hpd
      simp only [pow_zero, one_mul] at hmod
      exact hsmall p hp10 (by omega) hnot1113 hmod
    exact (hA1 n hn hS he h262 h61 h31 hodd (hodd4 hm1) hsmall hpf).trans (le_max_left _ _)
  by_cases ht1 : t = 1
  · subst ht1
    have hm4 : padicValNat 2 n % 4 = 2 := by simpa using hmt
    have hq : ∀ q ∈ (padicValNat 2 n).primeFactors, q ≠ 2 → q = 3 ∨ 131 ≤ q := by
      intro q hq hq2
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      by_contra! hnot
      obtain ⟨hq3, hqlt⟩ := hnot
      have hq5 : 5 ≤ q := by
        have h2le := hq'.two_le
        have := Nat.odd_iff.mp (hq'.odd_of_ne_two hq2)
        omega
      have hqle128 : q ≤ 128 := by
        have h129 : q ≠ 129 := fun h => (by norm_num : ¬ Nat.Prime 129) (h ▸ hq')
        have h130 : q ≠ 130 := fun h => (by norm_num : ¬ Nat.Prime 130) (h ▸ hq')
        omega
      have hmod := mod_two_mul_of_two_pow (t := 1) hmt (hq'.odd_of_ne_two hq2) hqd
      exact hsmall (2 * q) (by omega) (by omega) (by simp; omega) (by simpa using hmod)
    exact (hA2 n hn hS he h262 h61 h31 hsmall (Or.inl ⟨hm4, h5_of_4 hm4, hq⟩)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  by_cases ht2 : t = 2
  · subst ht2
    have hm8 : padicValNat 2 n % 8 = 4 := by simpa using hmt
    have hq : ∀ q ∈ (padicValNat 2 n).primeFactors, q ≠ 2 → 67 ≤ q := by
      intro q hq hq2
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      by_contra! hqlt
      have hq3 : 3 ≤ q := by
        have h2le := hq'.two_le
        omega
      have hqle64 : q ≤ 64 := by
        have h65 : q ≠ 65 := fun h => (by norm_num : ¬ Nat.Prime 65) (h ▸ hq')
        have h66 : q ≠ 66 := fun h => (by norm_num : ¬ Nat.Prime 66) (h ▸ hq')
        omega
      have hmod := mod_two_mul_of_two_pow (t := 2) hmt (hq'.odd_of_ne_two hq2) hqd
      exact hsmall (4 * q) (by omega) (by omega) (by simp; omega) (by simpa using hmod)
    exact (hA2 n hn hS he h262 h61 h31 hsmall (Or.inr (Or.inl ⟨hm8, h17_of_8 hm8, hq⟩))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  by_cases ht3 : t = 3
  · subst ht3
    have hm16 : padicValNat 2 n % 16 = 8 := by simpa using hmt
    have hq : ∀ q ∈ (padicValNat 2 n).primeFactors, q ≠ 2 → 37 ≤ q := by
      intro q hq hq2
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      by_contra! hqlt
      have hq3 : 3 ≤ q := by
        have h2le := hq'.two_le
        omega
      have hqle32 : q ≤ 32 := by
        have h33 : q ≠ 33 := fun h => (by norm_num : ¬ Nat.Prime 33) (h ▸ hq')
        have h34 : q ≠ 34 := fun h => (by norm_num : ¬ Nat.Prime 34) (h ▸ hq')
        have h35 : q ≠ 35 := fun h => (by norm_num : ¬ Nat.Prime 35) (h ▸ hq')
        have h36 : q ≠ 36 := fun h => (by norm_num : ¬ Nat.Prime 36) (h ▸ hq')
        omega
      have hmod := mod_two_mul_of_two_pow (t := 3) hmt (hq'.odd_of_ne_two hq2) hqd
      exact hsmall (8 * q) (by omega) (by omega) (by simp; omega) (by simpa using hmod)
    obtain ⟨h257, h43, h11⟩ := h257_of_16 hm16
    exact (hA2 n hn hS he h262 h61 h31 hsmall
      (Or.inr (Or.inr ⟨hm16, h257, h43, h11, hq⟩))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have ht20 : 20 ≤ t := by
      by_contra! htlt
      have h4le : 4 ≤ t := by omega
      interval_cases t
      · exact hsmall 16 (by omega) (by omega) (by decide) (by simpa using hmt)
      · exact hsmall 32 (by omega) (by omega) (by decide) (by simpa using hmt)
      · exact hsmall 64 (by omega) (by omega) (by decide) (by simpa using hmt)
      · exact hsmall 128 (by omega) (by omega) (by decide) (by simpa using hmt)
      · exact hsmall 256 (by omega) (by omega) (by decide) (by simpa using hmt)
      · exact hpow2 512 (by decide) (by simpa using hmt)
      · exact hpow2 1024 (by decide) (by simpa using hmt)
      · exact hpow2 2048 (by decide) (by simpa using hmt)
      · exact hpow2 4096 (by decide) (by simpa using hmt)
      · exact hpow2 8192 (by decide) (by simpa using hmt)
      · exact hpow2 16384 (by decide) (by simpa using hmt)
      · exact hpow2 32768 (by decide) (by simpa using hmt)
      · exact hpow2 65536 (by decide) (by simpa using hmt)
      · exact hpow2 131072 (by decide) (by simpa using hmt)
      · exact hpow2 262144 (by decide) (by simpa using hmt)
      · exact hpow2 524288 (by decide) (by simpa using hmt)
    have h20dvd : 1048576 ∣ padicValNat 2 n := by
      rw [hmu]
      exact (show (1048576 : ℕ) = 2 ^ 20 by decide) ▸
        (Nat.pow_dvd_pow 2 ht20).trans (dvd_mul_right _ _)
    exact (hA3 n hn hS he h262 h61 h31 h20dvd hsmall hpow2).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
