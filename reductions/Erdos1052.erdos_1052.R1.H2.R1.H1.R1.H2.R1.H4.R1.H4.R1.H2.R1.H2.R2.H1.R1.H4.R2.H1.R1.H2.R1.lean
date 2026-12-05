import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H4.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H4.R2.H1.R1.H2
-- Credit: @rudyschnare-tech
--
-- Here 53 is the only repeated odd prime, e = v_53(n) is a multiple of 32 and a = v_2(n) = 2 mod 4.
-- 3-ledger: a = 2 mod 4 gives 5 | 2^a + 1, so 5 | n, and 5 and 3 are simple; then 1 + 5 = 6 is a unitary
-- factor of 2n divisible by 3, so no other simple prime r = 2 mod 3 can divide n (it would give 9 | n).
-- If v_2(e) = k then 53^(2^k) + 1 divides 1 + 53^e, a unitary factor of 2n. This kills
-- v_2(e) = 5 (via 3283525959862263846587393 | 53^32+1, 2 mod 3), v_2(e) = 6 (via 10775964591637121 | 53^64+1, 2 mod 3), v_2(e) = 7 (via 257 | 53^128+1, 2 mod 3), v_2(e) = 8 (via 36353 | 53^256+1, 2 mod 3), v_2(e) = 9 (via 25601 | 53^512+1, 2 mod 3), v_2(e) = 10 (chain 212756577833231216641 -> 11 from 53^1024+1, ending in 11 = 2 mod 3), v_2(e) = 11 (via 25995071489 | 53^2048+1, 2 mod 3), v_2(e) = 12 (chain 6279254532097 -> 6761 from 53^4096+1, ending in 6761 = 2 mod 3), v_2(e) = 13 (chain 497221633 -> 2731987 -> 97571 from 53^8192+1, ending in 97571 = 2 mod 3), v_2(e) = 14 (via 65537 | 53^16384+1, 2 mod 3), v_2(e) = 15 (chain 2752513 -> 1376257 -> 43 -> 11 from 53^32768+1, ending in 11 = 2 mod 3), v_2(e) = 16 (chain 983826433 -> 173 from 53^65536+1, ending in 173 = 2 mod 3), v_2(e) = 17 (chain 786433 -> 11 from 53^131072+1, ending in 11 = 2 mod 3). A divisor = 2 mod 3 (odd, prime to 5 and 53) has a prime factor r = 2 mod 3 dividing n.
-- 5-ledger: 5 | 2^a + 1 as well, so a simple prime r = 4 mod 5 dividing n would give 25 | 2n.
-- Chain: a simple prime q of n puts its unitary factor 1 + q into 2n, so the odd primes of 1 + q divide n too.
-- What is left splits into H1 (v_2(e) = 18) and H2 (524288 | e).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1_H2_R1

theorem ud_one_add_dvd {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors) :
    1 + z ^ n.factorization z ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hz

theorem ud_pow_add_one_dvd {n z K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hK : n.factorization z % (2 * K) = K) : z ^ K + 1 ∣ 2 * n := by
  have hdm := Nat.div_add_mod (n.factorization z) (2 * K)
  rw [hK] at hdm
  have he : n.factorization z = K * (2 * (n.factorization z / (2 * K)) + 1) := by
    nth_rewrite 1 [← hdm]
    ring
  have hodd : Odd (2 * (n.factorization z / (2 * K)) + 1) := odd_two_mul_add_one _
  have h := hodd.nat_add_dvd_pow_add_pow (z ^ K) 1
  rw [one_pow, ← pow_mul, ← he, add_comm (z ^ n.factorization z) 1] at h
  exact h.trans (ud_one_add_dvd hn hz)

-- The 3-ledger: with a = 2 mod 4, 5 | 2^a + 1 and 1 + 5 = 6 is the only unitary factor that 3
-- divides, so no simple prime r = 2 mod 3 can divide n.
theorem ledger3_kill {n z d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz3 : z ≠ 3) (hz5 : z ≠ 5)
    (ha : padicValNat 2 n % 4 = 2) (hd : d ∣ 2 * n) (hd3 : d % 3 = 2) (hd2 : d % 2 = 1)
    (hd5 : ¬ 5 ∣ d) (hdz : ¬ z ∣ d) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨r, hr, hrd, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d hd3
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left (hrd.trans hd)
  have hr5 : r ≠ 5 := by
    rintro rfl
    exact hd5 hrd
  have hrz : r ≠ z := by
    rintro rfl
    exact hdz hrd
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h5a : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  have h2d : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    have := ud_one_add_dvd hn h2mem
    rwa [hfa] at this
  have h2d' : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [add_comm]
    exact h2d
  have h5n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5a.trans h2d')
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hv5 : n.factorization 5 = 1 := hsimple 5 h5mem (by norm_num) (fun h => hz5 h.symm)
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({5, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h5mem
    · exact hrmem
  have hpd : (1 + 5 ^ n.factorization 5) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hr5), hprod] at h
    exact h
  rw [hv5, hvr, pow_one, pow_one] at hpd
  have h3r : 3 ∣ 1 + r := by omega
  have h9 : 3 * 3 ∣ (1 + 5) * (1 + r) := Nat.mul_dvd_mul (by norm_num) h3r
  have h9n : 3 ^ 2 ∣ n := by
    have h := h9.trans hpd
    rw [show 3 * 3 = 3 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz3 ((hS 3).mp ⟨Nat.prime_three, by norm_num, h9n⟩).symm

-- The 5-ledger: with a = 2 mod 4, 5 | 2^a + 1, so a simple prime r = 4 mod 5 would put 5^2 into
-- (1 + 2^a) (1 + r), a divisor of 2n, and 5 would be repeated.
theorem ledger5_kill {n z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz5 : z ≠ 5)
    (ha : padicValNat 2 n % 4 = 2) (hr : r.Prime) (hrd : r ∣ 2 * n) (hr5 : r % 5 = 4)
    (hrz : r ≠ z) : False := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrn : r ∣ n :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hrd
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h5a : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hrz
  have hsub : ({2, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2mem
    · exact hrmem
  have hpd : (1 + 2 ^ n.factorization 2) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair (Ne.symm hr2), hprod] at h
    exact h
  rw [hfa, hvr, pow_one] at hpd
  have h5r : 5 ∣ 1 + r := by omega
  have h5a' : 5 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact h5a
  have h25 : 5 * 5 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + r) := Nat.mul_dvd_mul h5a' h5r
  have h25n : 5 ^ 2 ∣ n := by
    have h := h25.trans hpd
    rw [show 5 * 5 = 5 ^ 2 by norm_num] at h
    exact (by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h
  exact hz5 ((hS 5).mp ⟨by norm_num, by norm_num, h25n⟩).symm


-- A simple prime q of n gives the unitary factor 1 + q of 2n.
theorem chain_step {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hqd : q ∣ 2 * n) : q + 1 ∣ 2 * n := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have hqn : q ∣ n :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left hqd
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  obtain ⟨-, hsimple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hv : n.factorization q = 1 := hsimple q hqmem hq2 hqz
  have h := ud_one_add_dvd hn hqmem
  rw [hv, pow_one, add_comm] at h
  exact h

-- An odd prime p other than z with p ^ 2 | 2n would be a second repeated odd prime.
theorem square_kill {n z p : ℕ} (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpz : p ≠ z) (hd : p ^ 2 ∣ 2 * n) : False := by
  have h : p ^ 2 ∣ n :=
    (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).dvd_of_dvd_mul_left hd
  exact hpz ((hS p).mp ⟨hp, hp2, h⟩)

theorem pm_spec_gen (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ b e, f 0 b e = 1 % m)
    (hs : ∀ k b e, f (k + 1) b e = if e = 0 then 1 % m else
      if e % 2 = 1 then f k (b * b % m) (e / 2) * b % m else f k (b * b % m) (e / 2)) :
    ∀ fuel b e, e < 2 ^ fuel → f fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e h
    have he : e = 0 := by simpa using h
    subst he
    rw [h0, pow_zero]
  | succ k ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at h
      omega
    rw [hs]
    by_cases he : e = 0
    · subst he
      rw [if_pos rfl, pow_zero]
    · rw [if_neg he, ih (b * b % m) (e / 2) h2, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        congr 2
        omega
      · rw [if_neg ho]
        congr 2
        omega

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  have := (Nat.prime_dvd_prime_iff_eq hq (hl a ha)).mp hqa
  exact this ▸ ha

-- Lucas primality test, with the modular powers evaluated by square-and-multiply.
theorem prime_of_cert (p a : ℕ) (l : List ℕ) (hp : 2 ≤ p) (hfuel : p - 1 < 2 ^ 128)
    (hl : ∀ r ∈ l, r.Prime) (hprod : l.prod = p - 1)
    (hc : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a (p - 1) == 1 &&
      l.all (fun q => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a ((p - 1) / q) != 1)) = true) : p.Prime := by
  have hspec := pm_spec_gen p (fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2)) fuel)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [hspec 128 a (p - 1) hfuel] at h1
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd
    have hmem : q ∈ l := mem_of_dvd_prod hq l hl (hprod ▸ hqd)
    have hne := h2 q hmem
    rw [bne_iff_ne] at hne
    have hlt : (p - 1) / q < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [hspec 128 a _ hlt] at hne
    intro hcontra
    apply hne
    rw [← Nat.cast_pow] at hcontra
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / q)) 1 p).mp
      (by rw [hcontra, Nat.cast_one])
    rw [hmod]
    exact Nat.mod_eq_of_lt (by omega)

-- end lucas

set_option maxRecDepth 100000 in
theorem prime_212756577833231216641 : Nat.Prime 212756577833231216641 := by
  refine prime_of_cert 212756577833231216641 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 31723387, 36385721]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem prime_6279254532097 : Nat.Prime 6279254532097 := by
  refine prime_of_cert 6279254532097 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 109, 25759]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem split_two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) (he : n.factorization 53 % 32 = 0)
    (ha : padicValNat 2 n % 4 = 2) :
    (n.factorization 53 % 524288 = 262144) ∨
      n.factorization 53 % 524288 = 0 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨hzn, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzmem : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  have h64 : n.factorization 53 % 64 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 32) = 32 := by
      clear * - he hne
      omega
    have hd := (show 3283525959862263846587393 ∣ 53 ^ 32 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h128 : n.factorization 53 % 128 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 64) = 64 := by
      clear * - h64 hne
      omega
    have hd := (show 10775964591637121 ∣ 53 ^ 64 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h256 : n.factorization 53 % 256 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 128) = 128 := by
      clear * - h128 hne
      omega
    have hd := (show 257 ∣ 53 ^ 128 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h512 : n.factorization 53 % 512 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 256) = 256 := by
      clear * - h256 hne
      omega
    have hd := (show 36353 ∣ 53 ^ 256 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h1024 : n.factorization 53 % 1024 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 512) = 512 := by
      clear * - h512 hne
      omega
    have hd := (show 25601 ∣ 53 ^ 512 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h2048 : n.factorization 53 % 2048 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 1024) = 1024 := by
      clear * - h1024 hne
      omega
    have c0 : 212756577833231216641 ∣ 2 * n := (show 212756577833231216641 ∣ 53 ^ 1024 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 11 ∣ 2 * n := (show 11 ∣ 212756577833231216641 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS prime_212756577833231216641 (by norm_num) (by norm_num) c0)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h4096 : n.factorization 53 % 4096 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 2048) = 2048 := by
      clear * - h2048 hne
      omega
    have hd := (show 25995071489 ∣ 53 ^ 2048 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h8192 : n.factorization 53 % 8192 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 4096) = 4096 := by
      clear * - h4096 hne
      omega
    have c0 : 6279254532097 ∣ 2 * n := (show 6279254532097 ∣ 53 ^ 4096 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 6761 ∣ 2 * n := (show 6761 ∣ 6279254532097 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS prime_6279254532097 (by norm_num) (by norm_num) c0)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h16384 : n.factorization 53 % 16384 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 8192) = 8192 := by
      clear * - h8192 hne
      omega
    have c0 : 497221633 ∣ 2 * n := (show 497221633 ∣ 53 ^ 8192 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 2731987 ∣ 2 * n := (show 2731987 ∣ 497221633 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 497221633) (by norm_num) (by norm_num) c0)
    have c2 : 97571 ∣ 2 * n := (show 97571 ∣ 2731987 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 2731987) (by norm_num) (by norm_num) c1)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h32768 : n.factorization 53 % 32768 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 16384) = 16384 := by
      clear * - h16384 hne
      omega
    have hd := (show 65537 ∣ 53 ^ 16384 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h65536 : n.factorization 53 % 65536 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 32768) = 32768 := by
      clear * - h32768 hne
      omega
    have c0 : 2752513 ∣ 2 * n := (show 2752513 ∣ 53 ^ 32768 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 1376257 ∣ 2 * n := (show 1376257 ∣ 2752513 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 2752513) (by norm_num) (by norm_num) c0)
    have c2 : 43 ∣ 2 * n := (show 43 ∣ 1376257 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 1376257) (by norm_num) (by norm_num) c1)
    have c3 : 11 ∣ 2 * n := (show 11 ∣ 43 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 43) (by norm_num) (by norm_num) c2)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h131072 : n.factorization 53 % 131072 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 65536) = 65536 := by
      clear * - h65536 hne
      omega
    have c0 : 983826433 ∣ 2 * n := (show 983826433 ∣ 53 ^ 65536 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 173 ∣ 2 * n := (show 173 ∣ 983826433 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 983826433) (by norm_num) (by norm_num) c0)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h262144 : n.factorization 53 % 262144 = 0 := by
    by_contra hne
    have hK : n.factorization 53 % (2 * 131072) = 131072 := by
      clear * - h131072 hne
      omega
    have c0 : 786433 ∣ 2 * n := (show 786433 ∣ 53 ^ 131072 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 11 ∣ 2 * n := (show 11 ∣ 786433 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 786433) (by norm_num) (by norm_num) c0)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  by_cases hc : n.factorization 53 % 524288 = 262144
  · left
    exact hc
  · right
    clear * - h262144 hc
    omega

-- the case v_2(v_53(n)) = 18.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % 524288 = 262144 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    3391 ∣ n →
    (∃ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    padicValNat 2 n ≤ A

-- the case 524288 | v_53(n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % 524288 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    3391 ∣ n →
    (∃ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hS he h3 h4 h5 h6 h7 h8
  rcases split_two_adic hn hS he h5 with hc | hc
  · exact le_trans (hA1 n hn hS hc h3 h4 h5 h6 h7 h8) (le_max_left _ _)
  · exact le_trans (hA2 n hn hS hc h3 h4 h5 h6 h7 h8) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R1_H2_R1
