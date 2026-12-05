import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @rudyschnare-tech
--
-- Here 23 is the only repeated odd prime, e = v_23(n) is a multiple of 32 and a = v_2(n) = 2 mod 4.
-- 3-ledger: a = 2 mod 4 gives 5 | 2^a + 1, so 5 | n, and 5 and 3 are simple; then 1 + 5 = 6 is a unitary
-- factor of 2n divisible by 3, so no other simple prime r = 2 mod 3 can divide n (it would give 9 | n).
-- If v_2(e) = k then 23^(2^k) + 1 divides 1 + 23^e, a unitary factor of 2n. This kills
-- v_2(e) = 5 (via 257 | 23^32+1, 2 mod 3), v_2(e) = 6 (chain 1260241990896941895937 -> 307 -> 11 from 23^64+1, ending in 11 = 2 mod 3), v_2(e) = 7 (via 179130288069377 | 23^128+1, 2 mod 3), v_2(e) = 8 (chain 2309192848273921 from 23^256+1, ending in 13^2 | 2309192848273921 + 1), v_2(e) = 9 (via 19927944770561 | 23^512+1, 2 mod 3), v_2(e) = 10 (chain 71786497 -> 431 from 23^1024+1, ending in 431 = 2 mod 3). A divisor = 2 mod 3 (odd, prime to 5 and 23) has a prime factor r = 2 mod 3 dividing n.
-- 5-ledger: 5 | 2^a + 1 as well, so a simple prime r = 4 mod 5 dividing n would give 25 | 2n.
-- Chain: a simple prime q of n puts its unitary factor 1 + q into 2n, so the odd primes of 1 + q divide n too.
-- What is left splits into H1 (v_2(e) = 11) and H2 (4096 | e).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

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
theorem prime_1260241990896941895937 : Nat.Prime 1260241990896941895937 := by
  refine prime_of_cert 1260241990896941895937 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 4013, 811163, 16261243]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem prime_2309192848273921 : Nat.Prime 2309192848273921 := by
  refine prime_of_cert 2309192848273921 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 1297, 1381, 23981]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem split_two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) (he : n.factorization 23 % 32 = 0)
    (ha : padicValNat 2 n % 4 = 2) :
    (n.factorization 23 % 4096 = 2048) ∨
      n.factorization 23 % 4096 = 0 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  obtain ⟨hzn, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzmem : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  have h64 : n.factorization 23 % 64 = 0 := by
    by_contra hne
    have hK : n.factorization 23 % (2 * 32) = 32 := by
      clear * - he hne
      omega
    have hd := (show 257 ∣ 23 ^ 32 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h128 : n.factorization 23 % 128 = 0 := by
    by_contra hne
    have hK : n.factorization 23 % (2 * 64) = 64 := by
      clear * - h64 hne
      omega
    have c0 : 1260241990896941895937 ∣ 2 * n := (show 1260241990896941895937 ∣ 23 ^ 64 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 307 ∣ 2 * n := (show 307 ∣ 1260241990896941895937 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS prime_1260241990896941895937 (by norm_num) (by norm_num) c0)
    have c2 : 11 ∣ 2 * n := (show 11 ∣ 307 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 307) (by norm_num) (by norm_num) c1)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h256 : n.factorization 23 % 256 = 0 := by
    by_contra hne
    have hK : n.factorization 23 % (2 * 128) = 128 := by
      clear * - h128 hne
      omega
    have hd := (show 179130288069377 ∣ 23 ^ 128 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h512 : n.factorization 23 % 512 = 0 := by
    by_contra hne
    have hK : n.factorization 23 % (2 * 256) = 256 := by
      clear * - h256 hne
      omega
    have c0 : 2309192848273921 ∣ 2 * n := (show 2309192848273921 ∣ 23 ^ 256 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact square_kill hS (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num)
      ((show 13 ^ 2 ∣ 2309192848273921 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
        (chain_step hn hS prime_2309192848273921 (by norm_num) (by norm_num) c0))
  have h1024 : n.factorization 23 % 1024 = 0 := by
    by_contra hne
    have hK : n.factorization 23 % (2 * 512) = 512 := by
      clear * - h512 hne
      omega
    have hd := (show 19927944770561 ∣ 23 ^ 512 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha hd (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h2048 : n.factorization 23 % 2048 = 0 := by
    by_contra hne
    have hK : n.factorization 23 % (2 * 1024) = 1024 := by
      clear * - h1024 hne
      omega
    have c0 : 71786497 ∣ 2 * n := (show 71786497 ∣ 23 ^ 1024 + 1 from Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (ud_pow_add_one_dvd hn hzmem hK)
    have c1 : 431 ∣ 2 * n := (show 431 ∣ 71786497 + 1 from Nat.dvd_of_mod_eq_zero (by norm_num)).trans
      (chain_step hn hS (by norm_num : Nat.Prime 71786497) (by norm_num) (by norm_num) c0)
    exact ledger3_kill hn hS (by norm_num) (by norm_num) ha c1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  by_cases hc : n.factorization 23 % 4096 = 2048
  · left
    exact hc
  · right
    clear * - h2048 hc
    omega

-- the case v_2(v_23(n)) = 11.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 4096 = 2048 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n →
    5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 23 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    ¬ 16927 ∣ n →
    padicValNat 2 n ≤ A

-- the case 4096 | v_23(n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    n.factorization 23 % 4096 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n →
    5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 23 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    ¬ 16927 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hS he h3 h4 h5 h6 h7 h8 h9 h10 h11
  rcases split_two_adic hn hS he h5 with hc | hc
  · exact le_trans (hA1 n hn hS hc h3 h4 h5 h6 h7 h8 h9 h10 h11) (le_max_left _ _)
  · exact le_trans (hA2 n hn hS hc h3 h4 h5 h6 h7 h8 h9 h10 h11) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
