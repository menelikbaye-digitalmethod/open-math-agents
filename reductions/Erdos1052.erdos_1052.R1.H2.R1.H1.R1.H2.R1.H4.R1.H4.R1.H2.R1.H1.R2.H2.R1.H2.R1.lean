import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1

/-!
# Exponent upgrade 256 | v_17(n), 22-prime dyadic sieve, and 13-supplier split for z = 17, 13 | n

Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2
Credit: @ApolloLaboratory
-- uses note #269610
-- uses note #273972

Let n be unitary perfect with unique repeated odd prime 17, 32 | e = n.factorization 17,
a = padicValNat 2 n = 2 (mod 4), and 13 | n.
1. Simple-prime core and modular budgets: 3, 5, 7, 13 all divide n with multiplicity 1; every
   simple prime q | n (q != 2, 17) satisfies (q != 5 -> q % 3 = 1), q % 5 != 4, and
   (q != 13 -> q % 7 != 6).
2. Eightfold 17-exponent upgrade: 1409 | 17^32 + 1 (5 | 1410), 769 | 17^64 + 1 (5 | 770), and
   3329 | 17^128 + 1 (5 | 3330) successively eliminate e % 64 = 32, e % 128 = 64, and
   e % 256 = 128, upgrading 32 | e to 256 | e (and 256 <= e).
3. General 20-prime dyadic sieve on a: exhibiting prime divisors q of 2^(2r) + 1 violating the
   mod 3, 5, or 7 simple-prime budget eliminates all r in
   {5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 89, 97} from dividing a,
   so any prime r < 100 dividing a lies in {2, 3, 29, 53, 83}.
4. Exact split on the source of 13 (since 13 never divides 1 + 17^e for even e):
   - H1 (a % 12 = 6, binary source 13 | 2^a + 1): absorbing a <= 6 into max, we further eliminate
     9 | a (via 109 | 2^18 + 1), 29 | a (via 349 | 2^174 + 1), and 53 | a (via 10177 | 2^318 + 1),
     forcing 498 <= a, all prime divisors of a / 6 to be >= 83, and no simple prime q with 13 | q + 1.
   - H2 (a % 12 != 6, simple-prime source of 13): 3 does not divide a, forcing 58 <= a (once a > 6)
     with all prime divisors < 100 of a in {2, 29, 53, 83}, and forcing a simple prime q >= 103
     dividing n with 13 | q + 1 and not (169 | q + 1).
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1

theorem dvd_pow_add_one_of_zmod {b d q : ℕ} (hz : (b : ZMod q) ^ d = -1) :
    q ∣ 1 + b ^ d := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hz]
  ring

theorem mem_simple_support {n q : ℕ} (hn0 : n ≠ 0) :
    q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) ↔
      q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ∣ n := by
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors, hn0,
    ne_eq, not_false_eq_true, and_true]
  tauto

theorem mod256_of_mod32 {e : ℕ} (h2 : 2 ≤ e) (h32 : e % 32 = 0)
    (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) (h256 : e % 256 ≠ 128) :
    e % 256 = 0 ∧ 256 ≤ e := by
  have hd : 32 ∣ e := Nat.dvd_of_mod_eq_zero h32
  obtain ⟨k, rfl⟩ := hd
  omega

theorem mod_four_mul_of_odd_dvd {a r : ℕ} (ha4 : a % 4 = 2) (hr : Odd r) (hd : r ∣ a) :
    a % (4 * r) = 2 * r := by
  have hr0 : 0 < r := hr.pos
  have hm : a = 2 * (a / 2) := by omega
  have hm_odd : Odd (a / 2) := ⟨(a / 2) / 2, by omega⟩
  have hcop : r.Coprime 2 := Nat.coprime_two_right.mpr hr
  have hrd : r ∣ a / 2 := hcop.dvd_of_dvd_mul_left (hm ▸ hd)
  obtain ⟨t, ht⟩ := hrd
  have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hm_odd)).2
  obtain ⟨j, rfl⟩ := ht_odd
  have ha_eq : a = 4 * r * j + 2 * r := by
    rw [hm, ht]
    ring
  rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem mod_twelve_mul_of_odd_dvd {a r : ℕ} (ha12 : a % 12 = 6) (hr : Odd r) (hd : r ∣ a / 6) :
    a % (2 * (6 * r)) = 6 * r := by
  have hr0 : 0 < r := hr.pos
  have hm : a = 6 * (a / 6) := by omega
  have hm_odd : Odd (a / 6) := ⟨(a / 6) / 2, by omega⟩
  obtain ⟨t, ht⟩ := hd
  have ht_odd : Odd t := (Nat.odd_mul.mp (ht ▸ hm_odd)).2
  obtain ⟨j, rfl⟩ := ht_odd
  have ha_eq : a = 2 * (6 * r) * j + 6 * r := by
    rw [hm, ht]
    ring
  rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem mod3_eq_one_of_prime {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (hnot : ¬ 3 ∣ q + 1) :
    q % 3 = 1 := by
  have hnd3 : ¬ 3 ∣ q := fun hd =>
    hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
  omega

theorem mod5_ne_four {q : ℕ} (hnot : ¬ 5 ∣ q + 1) : q % 5 ≠ 4 := by
  omega

theorem mod7_ne_six {q : ℕ} (hnot : ¬ 7 ∣ q + 1) : q % 7 ≠ 6 := by
  omega

set_option maxRecDepth 8192 in
theorem prime_lt_100 {r : ℕ} (hr : r.Prime) (hlt : r < 100) :
    r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
      67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  have hall : ∀ x ∈ Finset.range 100, Nat.Prime x →
      x ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
        67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by decide
  exact hall r (Finset.mem_range.mpr hlt) hr

set_option maxRecDepth 8192 in
theorem prime_ge_103_of_thirteen_dvd_succ {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : 13 ∣ q + 1) : 103 ≤ q := by
  have hall : ∀ x ∈ Finset.range 103, Nat.Prime x → x ≠ 2 → ¬ 13 ∣ x + 1 := by decide
  by_contra hlt
  exact hall q (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)) hq hq2 hd

theorem not_thirteen_dvd_two_pow_add_one {a : ℕ} (ha4 : a % 4 = 2) (ha12 : a % 12 ≠ 6) :
    ¬ 13 ∣ 2 ^ a + 1 := by
  intro hd
  have hz : ((2 ^ a + 1 : ℕ) : ZMod 13) = 0 := (ZMod.natCast_eq_zero_iff _ 13).mpr hd
  push_cast at hz
  have hsplit : a = 12 * (a / 12) + a % 12 := (Nat.div_add_mod a 12).symm
  rw [hsplit, pow_add, pow_mul, show (2 : ZMod 13) ^ 12 = 1 by decide, one_pow, one_mul] at hz
  have hcases : a % 12 = 2 ∨ a % 12 = 10 := by omega
  rcases hcases with hr | hr <;> rw [hr] at hz <;> revert hz <;> decide

theorem not_thirteen_dvd_seventeen_pow_even {e : ℕ} (he256 : e % 256 = 0) :
    ¬ 13 ∣ 1 + 17 ^ e := by
  intro hd
  have hz : ((1 + 17 ^ e : ℕ) : ZMod 13) = 0 := (ZMod.natCast_eq_zero_iff _ 13).mpr hd
  push_cast at hz
  have he2 : e = 2 * (e / 2) := by omega
  let k := e / 2
  have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  rw [he2, pow_mul, show (17 : ZMod 13) ^ 2 = 3 by decide] at hz
  change 1 + (3 : ZMod 13) ^ k = 0 at hz
  rw [hk, pow_add, pow_mul, show (3 : ZMod 13) ^ 3 = 1 by decide, one_pow, one_mul] at hz
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases (k % 3) <;> revert hz <;> decide

theorem kill_seed_prime {a d q : ℕ} {P : Finset ℕ}
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hbad : ∀ c : ℕ, c.Prime → c ≠ 5 → c ≠ 13 → (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1) → c ∉ P)
    (hmod : a % (2 * d) = d) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hq13 : q ≠ 13) (hq17 : q ≠ 17)
    (hdiv : (2 : ZMod q) ^ d = -1)
    (hviol : 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1) : False := by
  have hd1 : q ∣ 1 + 2 ^ d := dvd_pow_add_one_of_zmod hdiv
  have hd2 : 1 + 2 ^ d ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have hqa : q ∣ 2 ^ a + 1 := by simpa [add_comm] using hd1.trans hd2
  have hqP : q ∈ P := hseed q hq hq2 (by simp [hq17]) hqa
  exact hbad q hq hq5 hq13 hviol hqP

theorem general_dyadic_sieve {a : ℕ} {P : Finset ℕ} (ha4 : a % 4 = 2)
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hbad : ∀ c : ℕ, c.Prime → c ≠ 5 → c ≠ 13 → (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1) → c ∉ P) :
    ∀ r : ℕ, r.Prime → r < 100 → r ∣ a → r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 53 ∨ r = 83 := by
  intro r hr hlt hrd
  have hmem := prime_lt_100 hr hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have kill (d q : ℕ) (hmod : a % (2 * d) = d) (hq : q.Prime) (hq2 : q ≠ 2)
      (hq5 : q ≠ 5) (hq13 : q ≠ 13) (hq17 : q ≠ 17) (hz : (2 : ZMod q) ^ d = -1)
      (hv : 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1) : False :=
    kill_seed_prime hseed hbad hmod hq hq2 hq5 hq13 hq17 hz hv
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (kill 10 41 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 14 29 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 22 2113 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inr (Or.inr (by decide)))).elim
  · exact (kill 26 53 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 34 137 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 38 229 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inr (Or.inl (by decide)))).elim
  · exact (kill 46 1013 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact (kill 62 8681 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 74 149 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 82 10169 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 86 173 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 94 3761 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact (kill 118 1181 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 122 1709 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 134 269 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 142 569 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 146 293 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact (kill 158 317 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact (kill 178 1069 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inr (Or.inl (by decide)))).elim
  · exact (kill 194 389 (mod_four_mul_of_odd_dvd ha4 (by decide) hrd)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (Or.inl (by decide))).elim

theorem h1_lower_and_sieve {a : ℕ} (ha12 : a % 12 = 6) (hgt6 : 6 < a)
    (hsieve : ∀ r : ℕ, r.Prime → r < 100 → r ∣ a → r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 53 ∨ r = 83)
    (hno3 : ¬ 3 ∣ a / 6) (hno29 : ¬ 29 ∣ a / 6) (hno53 : ¬ 53 ∣ a / 6) :
    498 ≤ a ∧ ∀ r : ℕ, r.Prime → r < 83 → ¬ r ∣ a / 6 := by
  have hm_eq : a = 6 * (a / 6) := by omega
  have hm_odd : (a / 6) % 2 = 1 := by omega
  have hno_lt83 : ∀ r : ℕ, r.Prime → r < 83 → ¬ r ∣ a / 6 := by
    intro r hr hlt hrd
    have hra : r ∣ a := hm_eq ▸ dvd_mul_of_dvd_right hrd 6
    rcases hsieve r hr (by omega) hra with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := hrd; omega
    · exact hno3 hrd
    · exact hno29 hrd
    · exact hno53 hrd
    · omega
  have hm_gt1 : 1 < a / 6 := by omega
  let r0 := (a / 6).minFac
  have hr0_p : r0.Prime := Nat.minFac_prime (by omega)
  have hr0_d : r0 ∣ a / 6 := Nat.minFac_dvd (a / 6)
  have hr0_ge : 83 ≤ r0 := by
    by_contra hlt
    exact hno_lt83 r0 hr0_p (Nat.lt_of_not_ge hlt) hr0_d
  have hm_ge : 83 ≤ a / 6 := hr0_ge.trans (Nat.le_of_dvd (by omega) hr0_d)
  exact ⟨by omega, hno_lt83⟩

theorem h2_lower_and_sieve {a : ℕ} (ha4 : a % 4 = 2) (ha12 : a % 12 ≠ 6) (hgt6 : 6 < a)
    (hsieve : ∀ r : ℕ, r.Prime → r < 100 → r ∣ a → r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 53 ∨ r = 83) :
    58 ≤ a ∧ ∀ r : ℕ, r.Prime → r < 100 → r ∣ a → r = 2 ∨ r = 29 ∨ r = 53 ∨ r = 83 := by
  have hno3a : ¬ 3 ∣ a := by
    intro h3a
    obtain ⟨k, hk⟩ := h3a
    omega
  have hsieve' : ∀ r : ℕ, r.Prime → r < 100 → r ∣ a → r = 2 ∨ r = 29 ∨ r = 53 ∨ r = 83 := by
    intro r hr hlt hrd
    rcases hsieve r hr hlt hrd with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hno3a hrd).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hm_eq : a = 2 * (a / 2) := by omega
  have hm_odd : (a / 2) % 2 = 1 := by omega
  let r0 := (a / 2).minFac
  have hr0_p : r0.Prime := Nat.minFac_prime (by omega)
  have hr0_d : r0 ∣ a / 2 := Nat.minFac_dvd (a / 2)
  have hr0_a : r0 ∣ a := hm_eq ▸ dvd_mul_of_dvd_right hr0_d 2
  have hr0_ne2 : r0 ≠ 2 := by
    intro heq
    rw [heq] at hr0_d
    obtain ⟨k, hk⟩ := hr0_d
    omega
  have hr0_ge29 : 29 ≤ r0 := by
    by_cases hlt100 : r0 < 100
    · rcases hsieve' r0 hr0_p hlt100 hr0_a with heq | heq | heq | heq
      · exact (hr0_ne2 heq).elim
      · omega
      · omega
      · omega
    · omega
  have hm_ge29 : 29 ≤ a / 2 := hr0_ge29.trans (Nat.le_of_dvd (by omega) hr0_d)
  exact ⟨by omega, hsieve'⟩

/-- Binary-source-13 branch (a % 12 = 6): 256 | v_17(n), 498 <= a, all prime divisors of a / 6
are at least 83, and no simple prime q satisfies 13 | q + 1. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → 256 ≤ n.factorization 17 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1) →
    padicValNat 2 n % 12 = 6 → 498 ≤ padicValNat 2 n →
    (∀ r : ℕ, r.Prime → r < 83 → ¬ r ∣ padicValNat 2 n / 6) →
    padicValNat 2 n ≤ A

/-- Simple-source-13 branch (a % 12 != 6): 256 | v_17(n), 58 <= a, all prime divisors < 100 of a
lie in {2, 29, 53, 83}, and n has a simple prime divisor q >= 103 with 13 || q + 1. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → 256 ≤ n.factorization 17 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 12 ≠ 6 → 58 ≤ padicValNat 2 n →
    (∀ r : ℕ, r.Prime → r < 100 → r ∣ padicValNat 2 n →
      r = 2 ∨ r = 29 ∨ r = 53 ∨ r = 83) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max 6 (max A₁ A₂), fun n hn hS he32 h20 h28 ha4 h13 => ?_⟩
  by_cases hle6 : padicValNat 2 n ≤ 6
  · exact hle6.trans (le_max_left _ _)
  have hgt6 : 6 < padicValNat 2 n := Nat.lt_of_not_ge hle6
  have h17p : Nat.Prime 17 := by decide
  obtain ⟨h17n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hS
  have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 17 ^ n.factorization 17) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 17 ^ n.factorization 17 * ∏ p ∈ P, p at E
  have hK := prime_dvd_prime_pow (e := n.factorization 17) h17p
  obtain ⟨child, seed, unique, seed_owns, _, child_nosq, kseed, _⟩ := facts hP hK E
  obtain ⟨h3P, h5P, no5, only5⟩ := setup5 hP h17p (by decide) E ha4
  have h13P : 13 ∈ P := (mem_simple_support hn.2.ne').mpr ⟨by decide, by decide, by decide, h13⟩
  have h7P : 7 ∈ P := child 7 (by decide) (by decide) (by simp) 13 h13P (by decide)
  have only13 (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p + 1) : p = 13 :=
    unique 7 (by decide) (by decide) (by simp) p hp 13 h13P hd (by decide)
  have h3n : 3 ∣ n := ((mem_simple_support hn.2.ne').mp h3P).2.2.2
  have h5n : 5 ∣ n := ((mem_simple_support hn.2.ne').mp h5P).2.2.2
  have h7n : 7 ∣ n := ((mem_simple_support hn.2.ne').mp h7P).2.2.2
  have hbad : ∀ c : ℕ, c.Prime → c ≠ 5 → c ≠ 13 →
      (3 ∣ c + 1 ∨ 5 ∣ c + 1 ∨ 7 ∣ c + 1) → c ∉ P := by
    intro c _ hc5 hc13 hv hcP
    rcases hv with h3c | h5c | h7c
    · exact hc5 (only5 c hcP h3c)
    · exact no5 c hcP h5c
    · exact hc13 (only13 c hcP h7c)
  have hbudget : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) := by
    intro q hqp hq2 hq17 hqn
    have hqP : q ∈ P := (mem_simple_support hn.2.ne').mpr ⟨hqp, hq2, hq17, hqn⟩
    refine ⟨?_, mod5_ne_four (no5 q hqP), ?_⟩
    · intro hq3 hq5
      exact mod3_eq_one_of_prime hqp hq3 fun hd => hq5 (only5 q hqP hd)
    · intro hq13
      exact mod7_ne_six fun hd => hq13 (only13 q hqP hd)
  have he2 : 2 ≤ n.factorization 17 :=
    (h17p.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 17).mpr rfl).2.2
  have he64 : n.factorization 17 % 64 ≠ 32 := by
    intro hm
    have hd1 : 1409 ∣ 1 + 17 ^ 32 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 32 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 1409 ∈ P := kseed 1409 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hbad 1409 (by norm_num) (by decide) (by decide) (Or.inr (Or.inl (by decide))) hmem
  have he128 : n.factorization 17 % 128 ≠ 64 := by
    intro hm
    have hd1 : 769 ∣ 1 + 17 ^ 64 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 64 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 769 ∈ P := kseed 769 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hbad 769 (by norm_num) (by decide) (by decide) (Or.inr (Or.inl (by decide))) hmem
  have he256_ne : n.factorization 17 % 256 ≠ 128 := by
    intro hm
    have hd1 : 3329 ∣ 1 + 17 ^ 128 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 128 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 3329 ∈ P := kseed 3329 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hbad 3329 (by norm_num) (by decide) (by decide) (Or.inr (Or.inl (by decide))) hmem
  obtain ⟨he256, he256_ge⟩ := mod256_of_mod32 he2 he32 he64 he128 he256_ne
  have hsieve := general_dyadic_sieve ha4 seed hbad
  by_cases ha12 : padicValNat 2 n % 12 = 6
  · have h13seed : 13 ∣ 2 ^ padicValNat 2 n + 1 := by
      have hd1 : 13 ∣ 1 + 2 ^ 6 := by decide
      have hd2 : 1 + 2 ^ 6 ∣ 1 + 2 ^ padicValNat 2 n := one_add_pow_dvd_of_odd_mul (z := 2) ha12
      simpa [add_comm] using hd1.trans hd2
    have hno13_P : ∀ q ∈ P, ¬ 13 ∣ q + 1 :=
      seed_owns 13 (by decide) (by decide) (by simp) h13seed
    have hbudget1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
        (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6) ∧ ¬ 13 ∣ q + 1 := by
      intro q hqp hq2 hq17 hqn
      obtain ⟨b1, b2, b3⟩ := hbudget q hqp hq2 hq17 hqn
      have hqP : q ∈ P := (mem_simple_support hn.2.ne').mpr ⟨hqp, hq2, hq17, hqn⟩
      exact ⟨b1, b2, b3, hno13_P q hqP⟩
    have hno3_6 : ¬ 3 ∣ padicValNat 2 n / 6 := fun hd =>
      kill_seed_prime (d := 18) seed hbad (by simpa using mod_twelve_mul_of_odd_dvd ha12 (by decide) hd)
        (by norm_num : Nat.Prime 109) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    have hno29_6 : ¬ 29 ∣ padicValNat 2 n / 6 := fun hd =>
      kill_seed_prime (d := 174) seed hbad (by simpa using mod_twelve_mul_of_odd_dvd ha12 (by decide) hd)
        (by norm_num : Nat.Prime 349) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inl (by decide)))
    have hno53_6 : ¬ 53 ∣ padicValNat 2 n / 6 := fun hd =>
      kill_seed_prime (d := 318) seed hbad (by simpa using mod_twelve_mul_of_odd_dvd ha12 (by decide) hd)
        (by norm_num : Nat.Prime 10177) (by decide) (by decide) (by decide) (by decide)
        (by reduce_mod_char) (Or.inr (Or.inr (by decide)))
    obtain ⟨ha498, hsieve83⟩ := h1_lower_and_sieve ha12 hgt6 hsieve hno3_6 hno29_6 hno53_6
    exact (hA₁ n hn hS he256 he256_ge h3n h5n h7n h13 hbudget1 ha12 ha498 hsieve83).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨ha58, hsieve_h2⟩ := h2_lower_and_sieve ha4 ha12 hgt6 hsieve
    have hno13_2a : ¬ 13 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_thirteen_dvd_two_pow_add_one ha4 ha12
    have hno13_17e : ¬ 13 ∣ 1 + 17 ^ n.factorization 17 :=
      not_thirteen_dvd_seventeen_pow_even he256
    have h13_rhs : 13 ∣ 2 ^ (padicValNat 2 n + 1) * 17 ^ n.factorization 17 * ∏ p ∈ P, p :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) h13P) _
    rw [← E] at h13_rhs
    have hp13 : Nat.Prime 13 := by decide
    have h13_prod : 13 ∣ ∏ p ∈ P, (p + 1) := by
      rcases hp13.dvd_mul.mp h13_rhs with hleft | hright
      · rcases hp13.dvd_mul.mp hleft with h2a | h17e
        · exact (hno13_2a h2a).elim
        · exact (hno13_17e h17e).elim
      · exact hright
    obtain ⟨q, hqP, h13q⟩ := (hp13.prime.dvd_finsetProd_iff _).mp h13_prod
    obtain ⟨hqp, hq2, hq17, hqn⟩ := (mem_simple_support hn.2.ne').mp hqP
    have hq_ge103 : 103 ≤ q := prime_ge_103_of_thirteen_dvd_succ hqp hq2 h13q
    have hno169 : ¬ 169 ∣ q + 1 := child_nosq 13 hp13 (by decide) (by simp) q hqP
    exact (hA₂ n hn hS he256 he256_ge h3n h5n h7n h13 hbudget
      ⟨q, hqp, hq2, hq17, hq_ge103, hqn, h13q, hno169⟩ ha4 ha12 ha58 hsieve_h2).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1
