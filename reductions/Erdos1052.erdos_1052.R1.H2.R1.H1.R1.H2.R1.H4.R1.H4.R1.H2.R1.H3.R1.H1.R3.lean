import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1
-- Credit: @tsik2011-dev

/-!
Eliminate all remaining subcases of z = 257, a = 8 (mod 16), 32 | e, 5 | n, 19 | n
except when 31 | n, not 37 | n, and all primes <= 151 other than 3, 5, 7, 19, 31 are absent:
  - not 7 | n gives total at most 1.92931 < 2;
  - 7 | n and 37 | n gives total at most 1.99821 < 2 (if not 127 | n) or kills 223 | n at > 2.0013
    and gives 1.99920 < 2 (if 127 | n and not 223 | n);
  - 7 | n, not 37 | n, and not 31 | n gives total at most 1.99166 < 2 via nx7 and nx127.
Splits the remaining regime (7 | n, 31 | n, not 37 | n, all other p <= 151 absent) by 223 | n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime
   one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (lower_kill nx7 nx127 table_finish_skip)

private theorem only_core {e : ℕ} (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) :
    c ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
    (hc.dvd_of_dvd_pow hd))

private theorem z257_skip : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ (2 ^ k * 257 - 1).Prime := by
  intro k hk1 hk3
  interval_cases k <;> norm_num

private theorem weighted_skip {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 3 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hbase : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 3 : ℕ) : ℚ) / ((257 ^ 3 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        (((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)) *
          (((2 ^ 3 * 257 : ℕ) : ℚ) / (((2 ^ 3 * 257 : ℕ) : ℚ) - 2)))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen hP (only_core (e := e)) (by positivity) E β hβ hstep
  have hpos (x : ℕ) (hx : x ∈ L) : 0 < β x :=
    lt_of_lt_of_le (by positivity) (hβ x (hLP hx)).1
  have hmersenne := mersenne_bound β (L.filter fun x => ¬ 257 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => by
      obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      intro r hr hr2 hrdiv
      have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
      exact hdiv (hrz ▸ hrdiv))
    (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1,
      (hβ x (hLP (Finset.mem_filter.mp hx).1)).2⟩) hbase
  have hother :
      (∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x) ≤
        ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hβ x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hother0 : 0 ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hC0 : 0 ≤ β 3 * β 7 * β 31 * β 127 * (2048 / 2047) := by
    obtain ⟨h3, h7, h31, h127⟩ := hbase
    have h3' : 0 ≤ β 3 := by linarith
    have h7' : 0 ≤ β 7 := by linarith
    have h31' : 0 ≤ β 31 := by linarith
    have h127' : 0 ≤ β 127 := by linarith
    positivity
  refine table_finish_skip (a0 := 24) (e0 := 3) (s := 3)
    hP (by norm_num : Nat.Prime 257) (by decide) z257_skip ha he hC0 ?_ hnum
  refine ⟨L, hLP, fun x hx c hc hn hd => Finset.mem_singleton.mp (hleaf x hx c hc hn hd), ?_⟩
  refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
  exact mul_le_mul hmersenne hother hother0 hC0

private theorem lower_kill_4_of {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hp0 : p ∉ ({3, 5, 7, 19} : Finset ℕ)) :
    29 ≤ p := by
  by_contra hlt
  have hpp : p.Prime := (hP p hp).1
  have hp2 : p ≠ 2 := (hP p hp).2
  have h25 : p ≤ 25 := by
    by_contra h26
    have hcases : p = 26 ∨ p = 27 ∨ p = 28 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hpp
  have hsub : insert p ({3, 5, 7, 19} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine lower_kill hP (by norm_num : Nat.Prime 257) E hsub ?_
  rw [Finset.prod_insert hp0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have hpq : (3 : ℚ) ≤ p := by exact_mod_cast (by
    have := hpp.two_le; omega : 3 ≤ p)
  have hp25 : (p : ℚ) ≤ 25 := by exact_mod_cast h25
  have hppos : (0 : ℚ) < p := by linarith
  norm_num
  rw [inv_eq_one_div, one_add_div hppos.ne', div_mul_eq_mul_div, le_div_iff₀ hppos]
  linarith

private theorem lower_kill_37_of {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h37 : 37 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hp0 : p ∉ ({3, 5, 7, 19, 37} : Finset ℕ)) :
    89 ≤ p := by
  by_contra hlt
  have hpp : p.Prime := (hP p hp).1
  have h85 : p ≤ 85 := by
    by_contra h86
    have hcases : p = 86 ∨ p = 87 ∨ p = 88 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hpp
  have hsub : insert p ({3, 5, 7, 19, 37} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine lower_kill hP (by norm_num : Nat.Prime 257) E hsub ?_
  rw [Finset.prod_insert hp0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have hppos : (0 : ℚ) < p := by exact_mod_cast hpp.pos
  have hp85 : (p : ℚ) ≤ 85 := by exact_mod_cast h85
  norm_num
  rw [inv_eq_one_div, one_add_div hppos.ne', div_mul_eq_mul_div, le_div_iff₀ hppos]
  linarith

private theorem lower_kill_31_of {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h31 : 31 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hp0 : p ∉ ({3, 5, 7, 19, 31} : Finset ℕ)) :
    152 ≤ p := by
  by_contra hlt
  have hsub : insert p ({3, 5, 7, 19, 31} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine lower_kill hP (by norm_num : Nat.Prime 257) E hsub ?_
  rw [Finset.prod_insert hp0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num
  have hppos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have hp151 : (p : ℚ) ≤ 151 := by exact_mod_cast (by omega : p ≤ 151)
  rw [inv_eq_one_div, one_add_div hppos.ne', div_mul_eq_mul_div, le_div_iff₀ hppos]
  linarith

private theorem supp19_ge37 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 19 ∣ p + 1) : 37 ≤ p := by
  have h2 : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have h38 : 38 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  obtain ⟨k, hk⟩ := h38
  have hk0 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  omega

private theorem supp19_ge151 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 19 ∣ p + 1)
    (hne37 : p ≠ 37) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) : 151 ≤ p := by
  have h2 : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have h38 : 38 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  by_contra hlt
  obtain ⟨k, hk⟩ := h38
  have hk4 : k < 4 := by omega
  obtain rfl : p = 38 * k - 1 := by omega
  interval_cases k
  · omega
  · contradiction
  · norm_num at hp
  · contradiction

private theorem not_prime_of_mul {a b p : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = p)
    (hp : p.Prime) : False := by
  rcases (Nat.dvd_prime hp).mp ⟨b, h.symm⟩ with rfl | rfl <;> nlinarith

private def check223 (k : ℕ) : Bool :=
  decide (12 < k) && (k % 2 == 0) && ((7 * k) % 49 != 0) &&
  ((7 * k) % 3 != 0) && ((7 * k) % 5 != 0) && ((7 * k) % 11 != 0) &&
  ((7 * k) % 13 != 0) && ((7 * k) % 17 != 0) && ((7 * k) % 19 != 0) &&
  ((7 * k) % 23 != 0) && ((7 * k) % 29 != 0) && ((7 * k) % 31 != 0) &&
  ((7 * k) % 41 != 0) && ((7 * k) % 43 != 0) && ((7 * k) % 47 != 0) &&
  ((7 * k) % 53 != 0) && ((7 * k) % 59 != 0) && ((7 * k) % 61 != 0) &&
  ((7 * k) % 67 != 0) && ((7 * k) % 71 != 0) && ((7 * k) % 73 != 0) &&
  ((7 * k) % 79 != 0) && ((7 * k) % 83 != 0) && (k != 16)

private theorem supp7_ge223 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h89 : 89 ≤ p)
    (h49 : ¬ 49 ∣ p + 1)
    (hex : ∀ q ∈ ({3, 5, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
      Finset ℕ), ¬ q ∣ p + 1) :
    223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hpodd := hp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ p + 1 := even_iff_two_dvd.mp hpodd.add_one
  have hk_even : k % 2 = 0 := by omega
  have hk2 : 12 < k := by omega
  have hk16 : k < 32 := by omega
  have nd : ∀ q, q ∈ ({3, 5, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) →
      (7 * k) % q ≠ 0 := fun q hq hm => hex q hq (hk ▸ Nat.dvd_of_mod_eq_zero hm)
  have h49m : (7 * k) % 49 ≠ 0 := fun hm => h49 (hk ▸ Nat.dvd_of_mod_eq_zero hm)
  have hdec : ∀ k : Fin 32, check223 k.val = false := by decide +kernel
  have h16 : k = 16 := by
    by_contra hne16
    have ht : check223 k = true := by
      simp only [check223, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
      repeat' apply And.intro
      all_goals first | assumption | (apply nd; decide)
    exact Bool.false_ne_true ((hdec ⟨k, hk16⟩).symm.trans ht)
  exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 37 = p) hp

private def check1777 (k : ℕ) : Bool :=
  decide (12 < k) && (k % 2 == 0) && (k != 32) && ((7 * k) % 49 != 0) &&
  ((7 * k) % 3 != 0) && ((7 * k) % 5 != 0) && ((7 * k) % 11 != 0) &&
  ((7 * k) % 13 != 0) && ((7 * k) % 17 != 0) && ((7 * k) % 19 != 0) &&
  ((7 * k) % 23 != 0) && ((7 * k) % 29 != 0) && ((7 * k) % 31 != 0) &&
  ((7 * k) % 41 != 0) && ((7 * k) % 43 != 0) && ((7 * k) % 47 != 0) &&
  ((7 * k) % 53 != 0) && ((7 * k) % 59 != 0) && ((7 * k) % 61 != 0) &&
  ((7 * k) % 67 != 0) && ((7 * k) % 71 != 0) && ((7 * k) % 73 != 0) &&
  ((7 * k) % 79 != 0) && ((7 * k) % 83 != 0) &&
  !(k == 16 || k == 64 || k == 74 || k == 128 || k == 148 || k == 178 ||
    k == 194 || k == 202 || k == 206 || k == 214 || k == 218 || k == 226)

private theorem supp7_ge1777 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h89 : 89 ≤ p)
    (hne223 : p ≠ 223) (h49 : ¬ 49 ∣ p + 1)
    (hex : ∀ q ∈ ({3, 5, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
      Finset ℕ), ¬ q ∣ p + 1) :
    1777 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hpodd := hp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ p + 1 := even_iff_two_dvd.mp hpodd.add_one
  have hk_even : k % 2 = 0 := by omega
  have hk12 : 12 < k := by omega
  have hk254 : k < 254 := by omega
  have hk32 : k ≠ 32 := by omega
  have nd : ∀ q, q ∈ ({3, 5, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) →
      (7 * k) % q ≠ 0 := fun q hq hm => hex q hq (hk ▸ Nat.dvd_of_mod_eq_zero hm)
  have h49m : (7 * k) % 49 ≠ 0 := fun hm => h49 (hk ▸ Nat.dvd_of_mod_eq_zero hm)
  have hdec : ∀ k : Fin 254, check1777 k.val = false := by decide +kernel
  have hcases : k = 16 ∨ k = 64 ∨ k = 74 ∨ k = 128 ∨ k = 148 ∨ k = 178 ∨
      k = 194 ∨ k = 202 ∨ k = 206 ∨ k = 214 ∨ k = 218 ∨ k = 226 := by
    by_contra hnone
    simp only [not_or] at hnone
    rcases hnone with ⟨h16, h64, h74, h128, h148, h178, h194, h202, h206, h214, h218, h226⟩
    have ht : check1777 k = true := by
      simp only [check1777, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne]
      repeat' apply And.intro
      all_goals first | assumption | (apply nd; decide)
    exact Bool.false_ne_true ((hdec ⟨k, hk254⟩).symm.trans ht)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 37 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 149 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 11 * 47 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 5 * 179 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 345 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 415 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 23 * 59 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 471 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 11 * 131 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 499 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 5 * 305 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 527 = p) hp

private def check7177 (k : ℕ) : Bool :=
  decide (2 < k) && (k % 2 == 0) && ((37 * k) % (37 * 37) != 0) &&
  ((37 * k) % 3 != 0) && ((37 * k) % 5 != 0) && ((37 * k) % 7 != 0) &&
  ((37 * k) % 11 != 0) && ((37 * k) % 13 != 0) && ((37 * k) % 17 != 0) &&
  ((37 * k) % 19 != 0) && ((37 * k) % 23 != 0) && ((37 * k) % 29 != 0) &&
  ((37 * k) % 31 != 0) && ((37 * k) % 41 != 0) && ((37 * k) % 43 != 0) &&
  ((37 * k) % 47 != 0) && ((37 * k) % 53 != 0) && ((37 * k) % 59 != 0) &&
  ((37 * k) % 61 != 0) && ((37 * k) % 67 != 0) && ((37 * k) % 71 != 0) &&
  ((37 * k) % 73 != 0) && ((37 * k) % 79 != 0) && ((37 * k) % 83 != 0) &&
  !(k == 4 || k == 8 || k == 16 || k == 32 || k == 64 || k == 128 || k == 178)

private theorem supp37_ge7177 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (h89 : 89 ≤ p)
    (hsq : ¬ 37 * 37 ∣ p + 1)
    (hex : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
      Finset ℕ), ¬ q ∣ p + 1) :
    7177 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hpodd := hp.odd_of_ne_two (by omega)
  have h2 : 2 ∣ p + 1 := even_iff_two_dvd.mp hpodd.add_one
  have hk_even : k % 2 = 0 := by omega
  have hk2 : 2 < k := by omega
  have hk194 : k < 194 := by omega
  have nd : ∀ q, q ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) →
      (37 * k) % q ≠ 0 := fun q hq hm => hex q hq (hk ▸ Nat.dvd_of_mod_eq_zero hm)
  have hsqm : (37 * k) % (37 * 37) ≠ 0 := fun hm => hsq (hk ▸ Nat.dvd_of_mod_eq_zero hm)
  have hdec : ∀ k : Fin 194, check7177 k.val = false := by decide +kernel
  have hcases : k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128 ∨ k = 178 := by
    by_contra hnone
    simp only [not_or] at hnone
    rcases hnone with ⟨h4, h8, h16, h32, h64, h128, h178⟩
    have ht : check7177 k = true := by
      simp only [check7177, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne]
      repeat' apply And.intro
      all_goals first | assumption | (apply nd; decide)
    exact Bool.false_ne_true ((hdec ⟨k, hk194⟩).symm.trans ht)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 49 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 5 * 59 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 197 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 7 * 169 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 789 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 5 * 947 = p) hp
  · exact not_prime_of_mul (by norm_num) (by norm_num) (by omega : 3 * 2195 = p) hp

private theorem case_no7 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 3 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (_h3 : 3 ∈ P) (h5 : 5 ∈ P) (h19 : 19 ∈ P) (hn7 : 7 ∉ P) : False := by
  classical
  obtain ⟨F1, -, F3, -, -, -, -, -⟩ := facts hP (only_core (e := e)) E
  have h3c : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hp3 =>
    F3 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hp3 (by decide)
  have h5c : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hp5 =>
    F3 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hp5 (by decide)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 16 / 9
    else if p = 5 then 4 / 3
    else if p = 7 then 1
    else if p = 19 then 10 / 9
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine weighted_skip hP ha he E β ?_ ?_ (by norm_num [β]) (by norm_num [β])
  · intro p hp
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · exact absurd (e7 ▸ hp) hn7
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    simpa [β, e3, e5, e7, e19] using one_add_le_B (hP p hp).1.two_le
  · intro p hp c hc hd hleast hmod
    by_cases e3 : c = 3
    · subst c
      have hp5 := h3c p hp hd
      subst hp5
      norm_num [β]
    by_cases e5 : c = 5
    · subst c
      have hp19 := h5c p hp hd
      subst hp19
      norm_num [β]
    by_cases e7 : c = 7
    · exact absurd (e7 ▸ hc) hn7
    by_cases e19 : c = 19
    · subst c
      have hp37 := supp19_ge37 (hP p hp).1 (hP p hp).2 hd
      have hp19 : p ≠ 19 := fun h => by rw [h] at hd; norm_num at hd
      have hp3 : p ≠ 3 := fun h => by rw [h] at hd; norm_num at hd
      have hp5 : p ≠ 5 := fun h => by rw [h] at hd; norm_num at hd
      have hp7 : p ≠ 7 := fun h => hn7 (h ▸ hp)
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp3, hp5, hp7, hp19]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 37) hp37)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (19 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    exfalso
    exact hmod (by simp [β, e3, e5, e7, e19])

private theorem case_37_no127 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 3 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h37 : 37 ∈ P)
    (hn127 : 127 ∉ P) : False := by
  classical
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP (only_core (e := e)) E
  have h3c : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hp3 =>
    F3 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hp3 (by decide)
  have h5c : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hp5 =>
    F3 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hp5 (by decide)
  have h19c : ∀ p ∈ P, 19 ∣ p + 1 → p = 37 := fun p hp hp19 =>
    F3 19 (by norm_num) (by decide) (by decide) p hp 37 h37 hp19 (by decide)
  have h89 : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 37} : Finset ℕ) → 89 ≤ p :=
    fun p hp hp0 => lower_kill_37_of hP E h3 h5 h7 h19 h37 hp hp0
  have hn31 : 31 ∉ P := fun h31 => by
    have := h89 31 h31 (by decide)
    omega
  let β : ℕ → ℚ := fun p =>
    if p = 3 then (32 / 19 : ℚ) * (38 / 37) * (7178 / 7176)
    else if p = 5 then (24 / 19 : ℚ) * (38 / 37) * (7178 / 7176)
    else if p = 19 then (20 / 19 : ℚ) * (38 / 37) * (7178 / 7176)
    else if p = 37 then (38 / 37 : ℚ) * (7178 / 7176)
    else if p = 7 then (8 / 7 : ℚ) * (224 / 222)
    else if p = 31 then 1
    else if p = 127 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine weighted_skip hP ha he E β ?_ ?_ (by norm_num [β]) (by norm_num [β])
  · intro p hp
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e37 : p = 37
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ hp) hn31
    by_cases e127 : p = 127
    · exact absurd (e127 ▸ hp) hn127
    simpa [β, e3, e5, e19, e37, e7, e31, e127] using one_add_le_B (hP p hp).1.two_le
  · intro p hp c hc hd hleast hmod
    by_cases e3 : c = 3
    · subst c; have hp5 := h3c p hp hd; subst hp5; norm_num [β]
    by_cases e5 : c = 5
    · subst c; have hp19 := h5c p hp hd; subst hp19; norm_num [β]
    by_cases e19 : c = 19
    · subst c; have hp37 := h19c p hp hd; subst hp37; norm_num [β]
    by_cases e31 : c = 31
    · exact absurd (e31 ▸ hc) hn31
    by_cases e127 : c = 127
    · exact absurd (e127 ▸ hc) hn127
    by_cases e37 : c = 37
    · subst c
      have hp0 : p ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      have hp89 := h89 p hp hp0
      have hsq : ¬ 37 * 37 ∣ p + 1 := F6 37 (by norm_num) (by decide) (by decide) p hp
      have hex : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
          Finset ℕ), ¬ q ∣ p + 1 := by
        intro q hqm hqp
        have hqpP : q ∈ P := F1 q (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          p hp hqp
        by_cases hq19 : q = 19
        · rw [hq19] at hqp
          have := h19c p hp hqp
          subst this; simp at hp0
        by_cases hq7 : q = 7
        · exact absurd (hleast 7 (by norm_num) (by decide) (by decide) (hq7 ▸ hqp)) (by decide)
        by_cases hq3 : q = 3
        · have := h3c p hp (hq3 ▸ hqp); subst this; simp at hp0
        by_cases hq5 : q = 5
        · have := h5c p hp (hq5 ▸ hqp); subst this; simp at hp0
        have hq0 : q ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega
        have := h89 q hqpP hq0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
        rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          omega
      have hp7177 := supp37_ge7177 (hP p hp).1 hd hp89 hsq hex
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp37 : p ≠ 37 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp37, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 7177) hp7177)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (37 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    by_cases e7 : c = 7
    · subst c
      have hp0 : p ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      have hp89 := h89 p hp hp0
      have hsq : ¬ 7 * 7 ∣ p + 1 := F6 7 (by norm_num) (by decide) (by decide) p hp
      have hex : ∀ q ∈ ({3, 5, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
          Finset ℕ), ¬ q ∣ p + 1 := by
        intro q hqm hqp
        have hqpP : q ∈ P := F1 q (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          p hp hqp
        by_cases hq19 : q = 19
        · have := h19c p hp (hq19 ▸ hqp); subst this; simp at hp0
        by_cases hq3 : q = 3
        · have := h3c p hp (hq3 ▸ hqp); subst this; simp at hp0
        by_cases hq5 : q = 5
        · have := h5c p hp (hq5 ▸ hqp); subst this; simp at hp0
        have hq0 : q ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega
        have := h89 q hqpP hq0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
        rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          omega
      have hp223 := supp7_ge223 (hP p hp).1 hd hp89 hsq hex
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp37 : p ≠ 37 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp37, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 223) hp223)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    exfalso
    exact hmod (by simp [β, e3, e5, e19, e37, e7, e31, e127])

private theorem case_37_127 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 3 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P) (h37 : 37 ∈ P)
    (h127 : 127 ∈ P) : False := by
  classical
  by_cases h223 : 223 ∈ P
  · refine lower_kill hP (by norm_num : Nat.Prime 257) E (S := {3, 5, 7, 19, 37, 127, 223}) ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      norm_num
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP (only_core (e := e)) E
  have h3c : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hp3 =>
    F3 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hp3 (by decide)
  have h5c : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hp5 =>
    F3 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hp5 (by decide)
  have h19c : ∀ p ∈ P, 19 ∣ p + 1 → p = 37 := fun p hp hp19 =>
    F3 19 (by norm_num) (by decide) (by decide) p hp 37 h37 hp19 (by decide)
  have h89 : ∀ p ∈ P, p ∉ ({3, 5, 7, 19, 37} : Finset ℕ) → 89 ≤ p :=
    fun p hp hp0 => lower_kill_37_of hP E h3 h5 h7 h19 h37 hp hp0
  have hn31 : 31 ∉ P := fun h31 => by
    have := h89 31 h31 (by decide)
    omega
  let β : ℕ → ℚ := fun p =>
    if p = 3 then (32 / 19 : ℚ) * (38 / 37) * (7178 / 7176)
    else if p = 5 then (24 / 19 : ℚ) * (38 / 37) * (7178 / 7176)
    else if p = 19 then (20 / 19 : ℚ) * (38 / 37) * (7178 / 7176)
    else if p = 37 then (38 / 37 : ℚ) * (7178 / 7176)
    else if p = 7 then (8 / 7 : ℚ) * (1778 / 1776)
    else if p = 31 then 1
    else if p = 127 then (128 / 127 : ℚ) * (4064 / 4062)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine weighted_skip hP ha he E β ?_ ?_ (by norm_num [β]) (by norm_num [β])
  · intro p hp
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e37 : p = 37
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ hp) hn31
    by_cases e127 : p = 127
    · subst p; norm_num [β]
    simpa [β, e3, e5, e19, e37, e7, e31, e127] using one_add_le_B (hP p hp).1.two_le
  · intro p hp c hc hd hleast hmod
    by_cases e3 : c = 3
    · subst c; have hp5 := h3c p hp hd; subst hp5; norm_num [β]
    by_cases e5 : c = 5
    · subst c; have hp19 := h5c p hp hd; subst hp19; norm_num [β]
    by_cases e19 : c = 19
    · subst c; have hp37 := h19c p hp hd; subst hp37; norm_num [β]
    by_cases e31 : c = 31
    · exact absurd (e31 ▸ hc) hn31
    by_cases e37 : c = 37
    · subst c
      have hp0 : p ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      have hp89 := h89 p hp hp0
      have hsq : ¬ 37 * 37 ∣ p + 1 := F6 37 (by norm_num) (by decide) (by decide) p hp
      have hex : ∀ q ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
          Finset ℕ), ¬ q ∣ p + 1 := by
        intro q hqm hqp
        have hqpP : q ∈ P := F1 q (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          p hp hqp
        by_cases hq19 : q = 19
        · have := h19c p hp (hq19 ▸ hqp); subst this; simp at hp0
        by_cases hq7 : q = 7
        · exact absurd (hleast 7 (by norm_num) (by decide) (by decide) (hq7 ▸ hqp)) (by decide)
        by_cases hq3 : q = 3
        · have := h3c p hp (hq3 ▸ hqp); subst this; simp at hp0
        by_cases hq5 : q = 5
        · have := h5c p hp (hq5 ▸ hqp); subst this; simp at hp0
        have hq0 : q ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega
        have := h89 q hqpP hq0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
        rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          omega
      have hp7177 := supp37_ge7177 (hP p hp).1 hd hp89 hsq hex
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp37 : p ≠ 37 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp37, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 7177) hp7177)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (37 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    by_cases e7 : c = 7
    · subst c
      have hp0 : p ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      have hp89 := h89 p hp hp0
      have hpne223 : p ≠ 223 := fun h => h223 (h ▸ hp)
      have hsq : ¬ 7 * 7 ∣ p + 1 := F6 7 (by norm_num) (by decide) (by decide) p hp
      have hex : ∀ q ∈ ({3, 5, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} :
          Finset ℕ), ¬ q ∣ p + 1 := by
        intro q hqm hqp
        have hqpP : q ∈ P := F1 q (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
          (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          p hp hqp
        by_cases hq19 : q = 19
        · have := h19c p hp (hq19 ▸ hqp); subst this; simp at hp0
        by_cases hq3 : q = 3
        · have := h3c p hp (hq3 ▸ hqp); subst this; simp at hp0
        by_cases hq5 : q = 5
        · have := h5c p hp (hq5 ▸ hqp); subst this; simp at hp0
        have hq0 : q ∉ ({3, 5, 7, 19, 37} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            omega
        have := h89 q hqpP hq0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
        rcases hqm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          omega
      have hp1777 := supp7_ge1777 (hP p hp).1 hd hp89 hpne223 hsq hex
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp37 : p ≠ 37 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp37, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 1777) hp1777)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    by_cases e127 : c = 127
    · subst c
      have hp4063 := nx127 (by norm_num : 17 ≤ 257) (hP p hp).1 hd (fun c' hc' hc2 hcz hdc =>
        hleast c' hc' hc2 hcz hdc)
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp37 : p ≠ 37 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp37, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 4063) hp4063)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    exfalso
    exact hmod (by simp [β, e3, e5, e19, e37, e7, e31, e127])

private theorem case_no37_no31 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 3 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P)
    (hn37 : 37 ∉ P) (hn31 : 31 ∉ P) : False := by
  classical
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP (only_core (e := e)) E
  have h3c : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hp3 =>
    F3 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hp3 (by decide)
  have h5c : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hp5 =>
    F3 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hp5 (by decide)
  have h29 : ∀ p ∈ P, p ∉ ({3, 5, 7, 19} : Finset ℕ) → 29 ≤ p :=
    fun p hp hp0 => lower_kill_4_of hP E h3 h5 h7 h19 hp hp0
  have hn13 : 13 ∉ P := fun h13 => by
    have := h29 13 h13 (by decide)
    omega
  let β : ℕ → ℚ := fun p =>
    if p = 3 then (32 / 19 : ℚ) * (152 / 150)
    else if p = 5 then (24 / 19 : ℚ) * (152 / 150)
    else if p = 19 then (20 / 19 : ℚ) * (152 / 150)
    else if p = 7 then (8 / 7 : ℚ) * (182 / 180)
    else if p = 31 then 1
    else if p = 127 then (128 / 127 : ℚ) * (4064 / 4062)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  refine weighted_skip hP ha he E β ?_ ?_ (by norm_num [β]) (by norm_num [β])
  · intro p hp
    by_cases e3 : p = 3
    · subst p; norm_num [β]
    by_cases e5 : p = 5
    · subst p; norm_num [β]
    by_cases e19 : p = 19
    · subst p; norm_num [β]
    by_cases e7 : p = 7
    · subst p; norm_num [β]
    by_cases e31 : p = 31
    · exact absurd (e31 ▸ hp) hn31
    by_cases e127 : p = 127
    · subst p; norm_num [β]
    simpa [β, e3, e5, e19, e7, e31, e127] using one_add_le_B (hP p hp).1.two_le
  · intro p hp c hc hd hleast hmod
    by_cases e3 : c = 3
    · subst c; have hp5 := h3c p hp hd; subst hp5; norm_num [β]
    by_cases e5 : c = 5
    · subst c; have hp19 := h5c p hp hd; subst hp19; norm_num [β]
    by_cases e31 : c = 31
    · exact absurd (e31 ▸ hc) hn31
    by_cases e19 : c = 19
    · subst c
      have hp0 : p ∉ ({3, 5, 7, 19} : Finset ℕ) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> norm_num at hd
      have hp29 := h29 p hp hp0
      have hpne37 : p ≠ 37 := fun h => hn37 (h ▸ hp)
      have hn3 : ¬ 3 ∣ p + 1 := fun h => by
        have := h3c p hp h; subst this; simp at hp0
      have hn5 : ¬ 5 ∣ p + 1 := fun h => by
        have := h5c p hp h; subst this; simp at hp0
      have hp151 := supp19_ge151 (hP p hp).1 (hP p hp).2 hd hpne37 hn3 hn5
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 151) hp151)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (19 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    by_cases e7 : c = 7
    · subst c
      have hsq : ¬ 7 * 7 ∣ p + 1 := F6 7 (by norm_num) (by decide) (by decide) p hp
      have h7cases := nx7 (by norm_num : 17 ≤ 257) (hP p hp).1 hd hsq
        (fun c' hc' hc2 hcz hdc => hleast c' hc' hc2 hcz hdc)
      have hp181 : 181 ≤ p := h7cases.resolve_left (fun h => hn13 (h ▸ hp))
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 181) hp181)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    by_cases e127 : c = 127
    · subst c
      have hp4063 := nx127 (by norm_num : 17 ≤ 257) (hP p hp).1 hd (fun c' hc' hc2 hcz hdc =>
        hleast c' hc' hc2 hcz hdc)
      have hub : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp19 : p ≠ 19 := by omega
        have hp7 : p ≠ 7 := by omega
        have hp31 : p ≠ 31 := by omega
        have hp127 : p ≠ 127 := by omega
        simp [β, hp3, hp5, hp19, hp7, hp31, hp127]
      have hba := hub.trans (B_anti (by norm_num : 2 ≤ 4063) hp4063)
      have hm := mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ))
      norm_num [β] at hm ⊢
      exact hm
    exfalso
    exact hmod (by simp [β, e3, e5, e19, e7, e31, e127])

private theorem mod32_ge2_imp_ge3 {e : ℕ} (he2 : 2 ≤ e) (he32 : e % 32 = 0) : 3 ≤ e := by
  omega

private theorem dispatch_cases {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 3 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) :
    7 ∈ P ∧ 37 ∉ P ∧ 31 ∈ P ∧
      (∀ p ∈ P, p ≤ 151 → p ∈ ({3, 5, 7, 19, 31} : Finset ℕ)) := by
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP (only_core (e := e)) E
  have h3P : 3 ∈ P := F1 3 (by norm_num) (by decide) (by decide) 5 h5P (by decide)
  have h7P : 7 ∈ P := by
    by_contra hn7
    exact case_no7 hP ha he E h3P h5P h19P hn7
  have hn37 : 37 ∉ P := by
    intro h37P
    by_cases h127P : 127 ∈ P
    · exact case_37_127 hP ha he E h3P h5P h7P h19P h37P h127P
    · exact case_37_no127 hP ha he E h3P h5P h7P h19P h37P h127P
  have h31P : 31 ∈ P := by
    by_contra hn31
    exact case_no37_no31 hP ha he E h3P h5P h7P h19P hn37 hn31
  refine ⟨h7P, hn37, h31P, fun p hp hple => ?_⟩
  by_contra hp0
  have hp152 := lower_kill_31_of hP E h3P h5P h7P h19P h31P hp hp0
  exact absurd (hp152.trans hple) (by decide)

/-- Remaining subcase with 7, 31, 223 | n, not 37 | n, and all simple primes <= 151 excluded outside
{3, 5, 7, 19, 31}. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → 7 ∣ n → ¬ 37 ∣ n → 31 ∣ n → 223 ∣ n →
    (∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ≤ 151 → p ∣ n →
      p ∈ ({3, 5, 7, 19, 31} : Finset ℕ)) →
    padicValNat 2 n ≤ A

/-- Remaining subcase with 7, 31 | n, not 37 | n, not 223 | n, and all simple primes <= 151
excluded outside {3, 5, 7, 19, 31}. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → 19 ∣ n → 7 ∣ n → ¬ 37 ∣ n → 31 ∣ n → ¬ 223 ∣ n →
    (∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ≤ 151 → p ∣ n →
      p ∈ ({3, 5, 7, 19, 31} : Finset ℕ)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 23 (max A1 A2), ?_⟩
  intro n h hS he32 ha16 h5dvd h19dvd
  by_cases ha : 24 ≤ padicValNat 2 n
  · have hz : Nat.Prime 257 := by norm_num
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
    have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
    have he2 : 2 ≤ n.factorization 257 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 257).mpr rfl).2.2
    have he3 : 3 ≤ n.factorization 257 := mod32_ge2_imp_ge3 he2 he32
    obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    have hmem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 →
        (q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) ↔ q ∣ n) :=
      fun q hqp hq2 hqz => by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
        exact ⟨fun hh => hh.1.2.2.1, fun hqd => ⟨⟨hq2, hqp, hqd, h.2.ne'⟩, hqz⟩⟩
    obtain ⟨h7P, hn37P, h31P, hsmallP⟩ := dispatch_cases hP ha he3 E
      ((hmem 5 (by norm_num) (by decide) (by decide)).mpr h5dvd)
      ((hmem 19 (by norm_num) (by decide) (by decide)).mpr h19dvd)
    have h7dvd : 7 ∣ n := (hmem 7 (by norm_num) (by decide) (by decide)).mp h7P
    have h37ndvd : ¬ 37 ∣ n :=
      fun h37d => hn37P ((hmem 37 (by norm_num) (by decide) (by decide)).mpr h37d)
    have h31dvd : 31 ∣ n := (hmem 31 (by norm_num) (by decide) (by decide)).mp h31P
    have hsmall : ∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ≤ 151 → p ∣ n →
        p ∈ ({3, 5, 7, 19, 31} : Finset ℕ) :=
      fun p hpp hp2 hpz hple hpd => hsmallP p ((hmem p hpp hp2 hpz).mpr hpd) hple
    by_cases h223dvd : 223 ∣ n
    · exact (h1 n h hS he32 ha16 h5dvd h19dvd h7dvd h37ndvd h31dvd h223dvd hsmall).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h2 n h hS he32 ha16 h5dvd h19dvd h7dvd h37ndvd h31dvd h223dvd hsmall).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · exact (Nat.le_of_lt_succ (Nat.lt_of_not_le ha)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R3
