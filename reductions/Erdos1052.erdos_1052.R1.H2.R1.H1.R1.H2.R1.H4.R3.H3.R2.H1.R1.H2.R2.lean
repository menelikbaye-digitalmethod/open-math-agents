import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1

/-!
# Sharpened 17-leaf peeling, forced primes {67, 103, 127}, 2-adic boost to 36, and 271 dichotomy

In `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2.H1.R1.H2` (unique repeated odd prime
`17` with `32768 ∣ e`, `a % 8 = 4`, `¬ 5 ∣ n`, `{3, 7, 11, 13, 31, 43, 61} ⊆ n.primeFactors`,
and every odd prime dividing `1 + 17 ^ e` congruent to `1 (mod 196608)`):

1. Using the unique suppliers `11 ↦ 3`, `13 ↦ 7`, `43 ↦ 11`, `61 ↦ 31` and `¬ 5 ∣ n`, every
   simple odd prime `p ∉ {3, 11}` satisfies `p % 3 = 1`, and any child `p ∈ P` of a prime `c ≥ 13`
   with `p + 1 = 2 * c * m` and `m ≤ 64` has `m ∈ {1, 4, 13, 16, 34, 43, 52, 61, 64}`.
2. Peeling `17`-leaves through `j = 1 (k ≤ 12)`, `j = 2 (k ≤ 8)`, `j = 3 (k ≤ 3)` and bounding
   `j ≥ 4` via `zleaf_box_bound`, we prove unconditionally via `master_gen`:
   - `67 ∣ n` (otherwise abundancy `≤ 1.9873 < 2`),
   - `103 ∣ n` (otherwise abundancy `≤ 1.9992 < 2`), locking `13` as supplied by `103`,
   - `127 ∣ n` (otherwise abundancy `≤ 1.9998 < 2`).
3. Combining the ten simple primes `{3, 7, 11, 13, 31, 43, 61, 67, 103, 127}`, `1 + 17 ^ e`,
   and an odd prime divisor `r ∣ 1 + 17 ^ e` (which satisfies `r % 196608 = 1`, hence is new)
   gives `2 ^ 30 ∣ 2 * n`, forcing `29 ≤ a` and thus `36 ≤ padicValNat 2 n` (`a % 8 = 4`).
4. Splitting cleanly on `271 ∣ n`:
   - `H1` (`271 ∣ n`): exact abundancy of `{3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 487, 541}`
     exceeds `2`, forcing `¬ (487 ∣ n ∧ 541 ∣ n)`.
   - `H2` (`¬ 271 ∣ n`): sharpened peeling forces both `577 ∣ n` (abundancy `≤ 1.9989 < 2`)
     and `487 ∣ n ∨ 823 ∣ n` (abundancy `≤ 1.9989 < 2`).

Credit: @NlkIas9
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen B_anti one_add_le_B mersenne_bound two_pow_of_no_odd_prime
   prime_dvd_prime_pow kernel_balance_one prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2
  (one_le_prod_rat prod_subset_one_le far_step zleaf_box_bound zleaf_fixed_j_bound zleaf_form)

-- Section 1. Universal multiplier filter for children of primes c >= 13 with c % 3 = 1.

private lemma valid_mul_le64_aux {m : ℕ} (hm1 : 1 ≤ m) (hm64 : m ≤ 64) (hm3 : m % 3 = 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ m) :
    m ∈ ({1, 4, 13, 16, 34, 43, 52, 61, 64} : Finset ℕ) := by
  have h5 : ¬ 5 ∣ m := hbad 5 (by decide)
  have h7 : ¬ 7 ∣ m := hbad 7 (by decide)
  have h11 : ¬ 11 ∣ m := hbad 11 (by decide)
  have h19 : ¬ 19 ∣ m := hbad 19 (by decide)
  have h23 : ¬ 23 ∣ m := hbad 23 (by decide)
  have h29 : ¬ 29 ∣ m := hbad 29 (by decide)
  have h31 : ¬ 31 ∣ m := hbad 31 (by decide)
  have h37 : ¬ 37 ∣ m := hbad 37 (by decide)
  have h41 : ¬ 41 ∣ m := hbad 41 (by decide)
  have h47 : ¬ 47 ∣ m := hbad 47 (by decide)
  have h53 : ¬ 53 ∣ m := hbad 53 (by decide)
  have h59 : ¬ 59 ∣ m := hbad 59 (by decide)
  simp only [mem_insert, mem_singleton]
  set t := m / 3
  have hm_eq : m = 3 * t + 1 := by omega
  have ht : t ≤ 21 := by omega
  interval_cases t <;> omega

private lemma valid_mul_le16_aux {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) (hm3 : m % 3 = 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ m) :
    m ∈ ({1, 4, 13, 16} : Finset ℕ) := by
  have h5 : ¬ 5 ∣ m := hbad 5 (by decide)
  have h7 : ¬ 7 ∣ m := hbad 7 (by decide)
  simp only [mem_insert, mem_singleton]
  set t := m / 3
  have hm_eq : m = 3 * t + 1 := by omega
  have ht : t ≤ 5 := by omega
  interval_cases t <;> omega

private lemma child_mul_decomp {c p : ℕ} (hc2 : c ≠ 2) (hc_prime : c.Prime)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p + 1) :
    ∃ m : ℕ, 1 ≤ m ∧ p + 1 = 2 * c * m := by
  have h2dvd : 2 ∣ p + 1 := by
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
    exact ⟨u + 1, by omega⟩
  have hcop : Nat.Coprime 2 c :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
      hc2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc_prime).mp h).symm
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2dvd hd
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  exact ⟨m, hm1, hm⟩

private lemma child_bad_primes {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h5P : 5 ∉ P)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P)
    (hF1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({17} : Finset ℕ) → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (hF3 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({17} : Finset ℕ) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    {p : ℕ} (hp : p ∈ P) (hp3_ne : p ≠ 3) (hp11 : p ≠ 11) (hp13 : p ≠ 13) (hp43 : p ≠ 43) (hp61 : p ≠ 61) :
    p % 3 = 1 ∧
      ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1 := by
  have hpp := (hP p hp).1
  have h3nd : ¬ 3 ∣ p + 1 := fun h =>
    hp11 (hF3 3 Nat.prime_three (by norm_num) (by decide) p hp 11 h11 h (by decide))
  have h5nd : ¬ 5 ∣ p + 1 := fun h =>
    h5P (hF1 5 Nat.prime_five (by norm_num) (by decide) p hp h)
  have h7nd : ¬ 7 ∣ p + 1 := fun h =>
    hp13 (hF3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 h (by decide))
  have h11nd : ¬ 11 ∣ p + 1 := fun h =>
    hp43 (hF3 11 (by norm_num) (by norm_num) (by decide) p hp 43 h43 h (by decide))
  have h31nd : ¬ 31 ∣ p + 1 := fun h =>
    hp61 (hF3 31 (by norm_num) (by norm_num) (by decide) p hp 61 h61 h (by decide))
  have h19P : 19 ∉ P := fun h19 =>
    h5P (hF1 5 Nat.prime_five (by norm_num) (by decide) 19 h19 (by decide))
  have h19nd : ¬ 19 ∣ p + 1 := fun h =>
    h19P (hF1 19 (by norm_num) (by norm_num) (by decide) p hp h)
  have h37nd : ¬ 37 ∣ p + 1 := fun h =>
    h19P (hF1 19 (by norm_num) (by norm_num) (by decide) 37
      (hF1 37 (by norm_num) (by norm_num) (by decide) p hp h) (by decide))
  have hmod2nd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ≠ 17 → r % 3 = 2 → ¬ r ∣ p + 1 := by
    intro r hr hr2 hr11 hr17 hr3 hdv
    have hrP : r ∈ P := hF1 r hr hr2 (by simp [hr17]) p hp hdv
    exact hr11 (hF3 3 Nat.prime_three (by norm_num) (by decide) r hrP 11 h11 (by omega) (by decide))
  have hp3 : p % 3 = 1 := by
    have hne0 : p % 3 ≠ 0 := fun h0 =>
      hp3_ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : p % 3 ≠ 2 := fun h2 => h3nd (by omega)
    omega
  refine ⟨hp3, fun r hr => ?_⟩
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3nd
  · exact h5nd
  · exact h7nd
  · exact h11nd
  · exact h19nd
  · exact hmod2nd 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hmod2nd 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact h31nd
  · exact h37nd
  · exact hmod2nd 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hmod2nd 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hmod2nd 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hmod2nd 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

private lemma child_le64_cases {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hd : c ∣ p + 1) (hsq : ¬ c ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1)
    (hlt : p < 2 * c * 65 - 1) :
    ∃ m ∈ ({1, 4, 13, 16, 34, 43, 52, 61, 64} : Finset ℕ), p = 2 * c * m - 1 ∧ ¬ c ∣ m := by
  obtain ⟨m, hm1, hm_eq⟩ := child_mul_decomp hc2 hc hp hp2 hd
  have hc2_le : 2 ≤ c := hc.two_le
  have hlt' : p + 1 < 2 * c * 65 := by omega
  have hm64 : m ≤ 64 := by nlinarith
  have hm3 : m % 3 = 1 := by
    have hmod : (p + 1) % 3 = ((2 * c) % 3 * (m % 3)) % 3 := by
      rw [hm_eq, Nat.mul_mod]
    have h2c : (2 * c) % 3 = 2 := by omega
    have hp1 : (p + 1) % 3 = 2 := by omega
    rw [h2c, hp1] at hmod
    have hm_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
    omega
  have hbad_m : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ m :=
    fun r hr hrm => hbad r hr (hrm.trans ⟨2 * c, by rw [hm_eq]; ring⟩)
  have hmem := valid_mul_le64_aux hm1 hm64 hm3 hbad_m
  have hnc : ¬ c ∣ m := fun hcm => by
    apply hsq
    obtain ⟨t, rfl⟩ := hcm
    exact ⟨2 * t, by rw [hm_eq]; ring⟩
  exact ⟨m, hmem, by omega, hnc⟩

private lemma child_le16_cases {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hd : c ∣ p + 1) (hsq : ¬ c ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1)
    (hlt : p < 2 * c * 17 - 1) :
    ∃ m ∈ ({1, 4, 13, 16} : Finset ℕ), p = 2 * c * m - 1 ∧ ¬ c ∣ m := by
  obtain ⟨m, hm1, hm_eq⟩ := child_mul_decomp hc2 hc hp hp2 hd
  have hc2_le : 2 ≤ c := hc.two_le
  have hlt' : p + 1 < 2 * c * 17 := by omega
  have hm16 : m ≤ 16 := by nlinarith
  have hm3 : m % 3 = 1 := by
    have hmod : (p + 1) % 3 = ((2 * c) % 3 * (m % 3)) % 3 := by
      rw [hm_eq, Nat.mul_mod]
    have h2c : (2 * c) % 3 = 2 := by omega
    have hp1 : (p + 1) % 3 = 2 := by omega
    rw [h2c, hp1] at hmod
    have hm_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
    omega
  have hbad_m : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ m :=
    fun r hr hrm => hbad r hr (hrm.trans ⟨2 * c, by rw [hm_eq]; ring⟩)
  have hmem := valid_mul_le16_aux hm1 hm16 hm3 hbad_m
  have hnc : ¬ c ∣ m := fun hcm => by
    apply hsq
    obtain ⟨t, rfl⟩ := hcm
    exact ⟨2 * t, by rw [hm_eq]; ring⟩
  exact ⟨m, hmem, by omega, hnc⟩

private lemma not_prime_of_mul {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with h1 | h2
  · omega
  · nlinarith

-- Section 2. Fast child-classification lemmas using explicit composite witnesses.

private lemma step_1117 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 1117 ∣ p + 1) (hsq : ¬ 1117 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    37977 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 7) (b := 319) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1787) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 113) (b := 257) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 31) (b := 1153) (by decide) (by decide) rfl hp

private lemma step_43_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 43 ∣ p + 1) (hsq : ¬ 43 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 1117 ∨ 5503 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, hnc⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 17) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 7) (b := 49) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 5) (b := 275) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 37) (b := 79) (by decide) (by decide) rfl hp
  · exact hnc (by decide)
  · exact not_prime_of_mul (a := 17) (b := 263) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1049) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

private lemma step_43_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 43 ∣ p + 1) (hsq : ¬ 43 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    5503 ≤ p := by
  rcases step_43_p1 hp hp2 hp3 hd hsq hbad with rfl | hge
  · exact False.elim (h13 (by norm_num))
  · exact hge

private lemma step_823_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 823 ∣ p + 1) (hsq : ¬ 823 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    21397 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 329) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 29) (b := 227) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_823_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 823 ∣ p + 1) (hsq : ¬ 823 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    27981 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 329) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 29) (b := 227) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 5) (b := 5267) (by decide) (by decide) rfl hp

private lemma step_103_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 103 ∣ p + 1) (hsq : ¬ 103 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 823 ∨ 2677 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 41) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_103_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 103 ∣ p + 1) (hsq : ¬ 103 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 823 ∨ 13183 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 41) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 5) (b := 659) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 47) (b := 149) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 17) (b := 521) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 5) (b := 2513) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

private lemma step_883 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 883 ∣ p + 1) (hsq : ¬ 883 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    30021 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 353) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 7) (b := 1009) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 11) (b := 2087) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 5651) (by decide) (by decide) rfl hp

private lemma step_13_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 103 ∨ p = 883 ∨ p = 1117 ∨ 1663 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, hnc⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 5) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact hnc (by decide)
  · exact not_prime_of_mul (a := 5) (b := 83) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · exact hnc (by decide)
  · exact not_prime_of_mul (a := 5) (b := 317) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

private lemma step_487 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 487 ∣ p + 1) (hsq : ¬ 487 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    15583 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 7) (b := 139) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 779) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 11) (b := 1151) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

private lemma step_1951 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 1951 ∣ p + 1) (hsq : ¬ 1951 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    15607 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 47) (b := 83) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_61_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 61 ∣ p + 1) (hsq : ¬ 61 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 487 ∨ 1951 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 11) (b := 11) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 5) (b := 317) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

private lemma step_61_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 61 ∣ p + 1) (hsq : ¬ 61 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 487 ∨ p = 1951 ∨ 7929 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, hnc⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 11) (b := 11) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact h13 (by norm_num)
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 11) (b := 377) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1049) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact hnc (by decide)
  · exact not_prime_of_mul (a := 37) (b := 211) (by decide) (by decide) rfl hp

private lemma step_3301 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 3301 ∣ p + 1) (hsq : ¬ 3301 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    26407 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 7) (b := 943) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_127_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 127 ∣ p + 1) (hsq : ¬ 127 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 3301 ∨ 15493 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 11) (b := 23) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 203) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 17) (b := 239) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1727) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 67) (b := 163) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 47) (b := 281) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_127_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 127 ∣ p + 1) (hsq : ¬ 127 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    15493 ≤ p := by
  rcases step_127_p1 hp hp2 hp3 hd hsq hbad with rfl | hge
  · exact False.elim (h13 (by norm_num))
  · exact hge

private lemma step_1741 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 1741 ∣ p + 1) (hsq : ¬ 1741 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    55711 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 59) (b := 59) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 19) (b := 733) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 9053) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

private lemma step_2143_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 2143 ∣ p + 1) (hsq : ¬ 2143 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    72861 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 857) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 7) (b := 2449) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 5) (b := 13715) (by decide) (by decide) rfl hp

private lemma step_67_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 67 ∣ p + 1) (hsq : ¬ 67 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 1741 ∨ 2143 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 7) (b := 19) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 107) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_67_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 67 ∣ p + 1) (hsq : ¬ 67 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 2143 ∨ 8709 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 7) (b := 19) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 107) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 5) (b := 911) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 7) (b := 823) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 11) (b := 743) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1715) (by decide) (by decide) rfl hp

private lemma step_4327_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 4327 ∣ p + 1) (hsq : ¬ 4327 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    147117 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 17) (b := 509) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 6923) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 13) (b := 10651) (by decide) (by decide) rfl hp

private lemma step_541_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 541 ∣ p + 1) (hsq : ¬ 541 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    4327 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 23) (b := 47) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_541_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 541 ∣ p + 1) (hsq : ¬ 541 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 4327 ∨ 36787 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 23) (b := 47) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 7) (b := 2473) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_271 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 271 ∣ p + 1) (hsq : ¬ 271 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 541 ∨ 18427 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 11) (b := 197) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1409) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 13) (b := 667) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_1087 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 1087 ∣ p + 1) (hsq : ¬ 1087 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    36957 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 41) (b := 53) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 1739) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 59) (b := 479) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 7) (b := 4969) (by decide) (by decide) rfl hp

private lemma step_1153 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 1153 ∣ p + 1) (hsq : ¬ 1153 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    39201 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_prime_of_mul (a := 5) (b := 461) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 23) (b := 401) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 31) (b := 967) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 7379) (by decide) (by decide) rfl hp

private lemma step_577 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 577 ∣ p + 1) (hsq : ¬ 577 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 1153 ∨ 70393 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 5) (b := 923) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 7) (b := 2143) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 37) (b := 499) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 7847) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 11) (b := 4511) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 23) (b := 2609) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_9241 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 9241 ∣ p + 1) : 18481 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm1, hm_eq⟩ := child_mul_decomp (by norm_num) (by norm_num) hp hp2 hd
  omega

private lemma step_4621_p1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 4621 ∣ p + 1) : 9241 ≤ p := by
  by_contra hlt
  obtain ⟨m, hm1, hm_eq⟩ := child_mul_decomp (by norm_num) (by norm_num) hp hp2 hd
  omega

private lemma step_4621_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 4621 ∣ p + 1) (hsq : ¬ 4621 ^ 2 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 9241 ∨ 314227 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le64_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 7) (b := 5281) (by decide) (by decide) rfl hp
  · exact h13 (by norm_num)
  · exact not_prime_of_mul (a := 29) (b := 5099) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega
  · clear hsq hbad hd; omega

private lemma step_2311 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1)
    (hd : 2311 ∣ p + 1) (hsq : ¬ 2311 ^ 2 ∣ p + 1)
    (hbad : ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1) :
    p = 4621 ∨ 73951 ≤ p := by
  by_contra h; push Not at h
  obtain ⟨m, hm, rfl, _⟩ := child_le16_cases (by norm_num) (by norm_num) (by decide)
    hp hp2 hp3 hd hsq hbad (by clear hsq hbad hd; omega)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · clear hsq hbad hd; omega
  · exact not_prime_of_mul (a := 7) (b := 2641) (by decide) (by decide) rfl hp
  · exact not_prime_of_mul (a := 5) (b := 12017) (by decide) (by decide) rfl hp
  · clear hsq hbad hd; omega

-- Section 3. Sharpened 17-leaf peeling (j=1 k<=12, j=2 k<=8, j=3 k<=3, j>=4).

private lemma z17_deep_peel {P L : Finset ℕ} (β : ℕ → ℚ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleaf17 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17)
    (hβ : ∀ q ∈ L.filter (fun x => 17 ∣ x + 1), 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    {M1 M2 : ℚ} (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2)
    (hM1 : ∏ q ∈ (L.filter (fun x => 17 ∣ x + 1)).filter
      (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 12), β q ≤ M1)
    (hM2 : ∏ q ∈ (L.filter (fun x => 17 ∣ x + 1)).filter
      (fun q => padicValNat 17 (q + 1) = 2 ∧ padicValNat 2 (q + 1) ≤ 8), β q ≤ M2) :
    ∏ q ∈ L.filter (fun x => 17 ∣ x + 1), β q ≤
      (M1 * (69632 / 69630)) * (M2 * (73984 / 73982)) * (39304 / 39302) * (83521 / 83518) := by
  have hz : Nat.Prime 17 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 17) := ⟨hz⟩
  set S := L.filter (fun x => 17 ∣ x + 1)
  have hSform := zleaf_form hz (by norm_num) hP hLP hleaf17
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat 17 (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * 17 ^ padicValNat 17 (q + 1) := by
    intro q hq
    obtain ⟨k, j, hk, hj, hkj⟩ := hSform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    have hv17 : padicValNat 17 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
          omega), zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk, hv17 ▸ hj, by rwa [hv2, hv17]⟩
  set S1 := S.filter (fun q => padicValNat 17 (q + 1) = 1)
  set Sge2 := S.filter (fun q => ¬ padicValNat 17 (q + 1) = 1)
  set S2 := Sge2.filter (fun q => padicValNat 17 (q + 1) = 2)
  set Sge3 := Sge2.filter (fun q => ¬ padicValNat 17 (q + 1) = 2)
  set S3 := Sge3.filter (fun q => padicValNat 17 (q + 1) = 3)
  set S4 := Sge3.filter (fun q => ¬ padicValNat 17 (q + 1) = 3)
  have hS1_lo_eq : S1.filter (fun q => padicValNat 2 (q + 1) ≤ 12) =
      S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 12) := by
    ext q; simp only [S1, mem_filter]; tauto
  have hS1_hi : ∏ q ∈ S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 12), β q ≤ 69632 / 69630 := by
    have h := zleaf_fixed_j_bound hz (by norm_num) (k0 := 13) (j := 1) (by norm_num) (by norm_num)
      (S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 12)) β
      (fun q hq => hβ q (mem_filter.mp (mem_filter.mp hq).1).1)
      (fun q hq => by
        have h1 := mem_filter.mp hq
        have h2 := mem_filter.mp h1.1
        obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
        exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
    exact h.trans (by norm_num)
  have hS1 : ∏ q ∈ S1, β q ≤ M1 * (69632 / 69630) := by
    rw [← prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) ≤ 12) β]
    exact mul_le_mul (hS1_lo_eq ▸ hM1) hS1_hi
      (prod_nonneg fun q hq => (hβ q (mem_filter.mp (mem_filter.mp hq).1).1).1) hM1_nn
  have hS2_lo_eq : S2.filter (fun q => padicValNat 2 (q + 1) ≤ 8) =
      S.filter (fun q => padicValNat 17 (q + 1) = 2 ∧ padicValNat 2 (q + 1) ≤ 8) := by
    ext q; simp only [S2, Sge2, mem_filter]; constructor
    · rintro ⟨⟨⟨hS, _⟩, h2⟩, hk⟩; exact ⟨hS, h2, hk⟩
    · rintro ⟨hS, h2, hk⟩; exact ⟨⟨⟨hS, by omega⟩, h2⟩, hk⟩
  have hS2_hi : ∏ q ∈ S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 8), β q ≤ 73984 / 73982 := by
    have h := zleaf_fixed_j_bound hz (by norm_num) (k0 := 9) (j := 2) (by norm_num) (by norm_num)
      (S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 8)) β
      (fun q hq => hβ q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
      (fun q hq => by
        have h1 := mem_filter.mp hq
        have h2 := mem_filter.mp h1.1
        have h3 := mem_filter.mp h2.1
        obtain ⟨_, _, hkj⟩ := hv_pair q h3.1
        exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
    exact h.trans (by norm_num)
  have hS2 : ∏ q ∈ S2, β q ≤ M2 * (73984 / 73982) := by
    rw [← prod_filter_mul_prod_filter_not S2 (fun q => padicValNat 2 (q + 1) ≤ 8) β]
    exact mul_le_mul (hS2_lo_eq ▸ hM2) hS2_hi
      (prod_nonneg fun q hq => (hβ q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).1) hM2_nn
  have hS3 : ∏ q ∈ S3, β q ≤ 39304 / 39302 := by
    have h := zleaf_fixed_j_bound hz (by norm_num) (k0 := 4) (j := 3) (by norm_num) (by norm_num)
      S3 β
      (fun q hq => hβ q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
      (fun q hq => by
        have h1 := mem_filter.mp hq
        have h2 := mem_filter.mp h1.1
        have h3 := mem_filter.mp h2.1
        have hqp := (hP q (hLP (mem_filter.mp h3.1).1)).1
        obtain ⟨hk1, _, hkj⟩ := hv_pair q h3.1
        rw [h1.2] at hkj
        have hk4 : 4 ≤ padicValNat 2 (q + 1) := by
          by_contra hklt
          set k := padicValNat 2 (q + 1)
          have hqval : q = 2 ^ k * 17 ^ 3 - 1 := by omega
          rw [hqval] at hqp
          interval_cases k
          · exact not_prime_of_mul (a := 3) (b := 3275) (by decide) (by decide) rfl hqp
          · exact not_prime_of_mul (a := 43) (b := 457) (by decide) (by decide) rfl hqp
          · exact not_prime_of_mul (a := 3) (b := 13101) (by decide) (by decide) rfl hqp
        exact ⟨padicValNat 2 (q + 1), hk4, hkj⟩)
    exact h.trans (by norm_num)
  have hS4 : ∏ q ∈ S4, β q ≤ 83521 / 83518 := by
    have h := zleaf_box_bound hz (by norm_num) (k0 := 1) (j0 := 4) (by norm_num) (by norm_num)
      S4 β
      (fun q hq => hβ q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
      (fun q hq => by
        have h1 := mem_filter.mp hq
        have h2 := mem_filter.mp h1.1
        have h3 := mem_filter.mp h2.1
        obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h3.1
        exact ⟨padicValNat 2 (q + 1), padicValNat 17 (q + 1), hk1, by omega, hkj⟩)
    exact h.trans (by norm_num)
  have hS_split : ∏ q ∈ S, β q =
      ((∏ q ∈ S1, β q) * (∏ q ∈ S2, β q)) * (∏ q ∈ S3, β q) * (∏ q ∈ S4, β q) := by
    rw [← prod_filter_mul_prod_filter_not S (fun q => padicValNat 17 (q + 1) = 1) β,
        ← prod_filter_mul_prod_filter_not Sge2 (fun q => padicValNat 17 (q + 1) = 2) β,
        ← prod_filter_mul_prod_filter_not Sge3 (fun q => padicValNat 17 (q + 1) = 3) β]
    ring
  rw [hS_split]
  have hnn2 : 0 ≤ ∏ q ∈ S2, β q :=
    prod_nonneg fun q hq => (hβ q (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hnn3 : 0 ≤ ∏ q ∈ S3, β q :=
    prod_nonneg fun q hq => (hβ q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).1
  have hnn4 : 0 ≤ ∏ q ∈ S4, β q :=
    prod_nonneg fun q hq => (hβ q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).1
  have hb1_nn : 0 ≤ M1 * (69632 / 69630) := mul_nonneg hM1_nn (by norm_num)
  have hb2_nn : 0 ≤ M2 * (73984 / 73982) := mul_nonneg hM2_nn (by norm_num)
  have h12 := mul_le_mul hS1 hS2 hnn2 hb1_nn
  have h123 := mul_le_mul h12 hS3 hnn3 (mul_nonneg hb1_nn hb2_nn)
  exact mul_le_mul h123 hS4 hnn4 (mul_nonneg (mul_nonneg hb1_nn hb2_nn) (by norm_num))

private lemma z17_j1_sub {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleaf17 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17) :
    (L.filter (fun x => 17 ∣ x + 1)).filter
      (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 12) ⊆ {67, 271, 1087} := by
  have hz : Nat.Prime 17 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 17) := ⟨hz⟩
  have hSform := zleaf_form hz (by norm_num) hP hLP hleaf17
  intro q hq
  obtain ⟨hqS, hv17, hv2⟩ := mem_filter.mp hq
  have hqp := (hP q (hLP (mem_filter.mp hqS).1)).1
  obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
  have hk_eq : k = padicValNat 2 (q + 1) := by
    rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
        omega), add_zero]
  have hj_eq : j = padicValNat 17 (q + 1) := by
    rw [hkj, padicValNat.mul (by positivity) (by positivity),
      padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
        omega), zero_add, padicValNat.prime_pow]
  have hk12 : k ≤ 12 := by omega
  have hj1' : j = 1 := by omega
  rw [hj1', pow_one] at hkj
  have hqval : q = 2 ^ k * 17 - 1 := by omega
  simp only [mem_insert, mem_singleton]
  rw [hqval] at hqp ⊢
  interval_cases k
  · exact False.elim (not_prime_of_mul (a := 3) (b := 11) (by decide) (by decide) rfl hqp)
  · left; rfl
  · exact False.elim (not_prime_of_mul (a := 3) (b := 45) (by decide) (by decide) rfl hqp)
  · right; left; rfl
  · exact False.elim (not_prime_of_mul (a := 3) (b := 181) (by decide) (by decide) rfl hqp)
  · right; right; rfl
  · exact False.elim (not_prime_of_mul (a := 3) (b := 725) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 19) (b := 229) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 3) (b := 2901) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 13) (b := 1339) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 3) (b := 11605) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 179) (b := 389) (by decide) (by decide) rfl hqp)

private lemma z17_j2_sub {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hLP : L ⊆ P)
    (hleaf17 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17) :
    (L.filter (fun x => 17 ∣ x + 1)).filter
      (fun q => padicValNat 17 (q + 1) = 2 ∧ padicValNat 2 (q + 1) ≤ 8) ⊆ {577, 2311} := by
  have hz : Nat.Prime 17 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 17) := ⟨hz⟩
  have hSform := zleaf_form hz (by norm_num) hP hLP hleaf17
  intro q hq
  obtain ⟨hqS, hv17, hv2⟩ := mem_filter.mp hq
  have hqp := (hP q (hLP (mem_filter.mp hqS).1)).1
  obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hqS
  have hk_eq : k = padicValNat 2 (q + 1) := by
    rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
        omega), add_zero]
  have hj_eq : j = padicValNat 17 (q + 1) := by
    rw [hkj, padicValNat.mul (by positivity) (by positivity),
      padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
        omega), zero_add, padicValNat.prime_pow]
  have hk8 : k ≤ 8 := by omega
  have hj2' : j = 2 := by omega
  rw [hj2'] at hkj
  have hqval : q = 2 ^ k * 17 ^ 2 - 1 := by omega
  simp only [mem_insert, mem_singleton]
  rw [hqval] at hqp ⊢
  interval_cases k
  · left; rfl
  · exact False.elim (not_prime_of_mul (a := 3) (b := 385) (by decide) (by decide) rfl hqp)
  · right; rfl
  · exact False.elim (not_prime_of_mul (a := 3) (b := 1541) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 7) (b := 1321) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 3) (b := 6165) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 71) (b := 521) (by decide) (by decide) rfl hqp)
  · exact False.elim (not_prime_of_mul (a := 3) (b := 24661) (by decide) (by decide) rfl hqp)

private lemma close_at {m m0 : ℕ} {KK R : ℚ} (hm : m0 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ m0) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ m0 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ m0) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

-- Section 4. Generic master_gen runner parameterized by β and explicit leaf caps.

private lemma run_peeled_kill {m m0 e : ℕ} {P : Finset ℕ}
    (he : 8 ≤ e) (hm : m0 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * (17 ^ e) * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (w3 w7 w31 w127 w67 w271 w1087 w577 w2311 : ℚ)
    (hw3 : 1 ≤ w3 ∧ (3 ∈ P → β 3 = w3))
    (hw7 : 1 ≤ w7 ∧ (7 ∈ P → β 7 = w7))
    (hw31 : 1 ≤ w31 ∧ (31 ∈ P → β 31 = w31))
    (hw127 : 1 ≤ w127 ∧ (127 ∈ P → β 127 = w127))
    (hw67 : 1 ≤ w67 ∧ (67 ∈ P → β 67 = w67))
    (hw271 : 1 ≤ w271 ∧ (271 ∈ P → β 271 = w271))
    (hw1087 : 1 ≤ w1087 ∧ (1087 ∈ P → β 1087 = w1087))
    (hw577 : 1 ≤ w577 ∧ (577 ∈ P → β 577 = w577))
    (hw2311 : 1 ≤ w2311 ∧ (2311 ∈ P → β 2311 = w2311))
    (hnum : (1 + 1 / (2 : ℚ) ^ m0) * (1 + 1 / (17 : ℚ) ^ 8) *
      (((w3 * w7 * w31 * w127) * (2048 / 2047)) *
        (((w67 * w271 * w1087) * (69632 / 69630)) *
         ((w577 * w2311) * (73984 / 73982)) * (39304 / 39302) * (83521 / 83518))) < 2) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have hK0 : 0 < 17 ^ e := by positivity
  have hKK : ((1 + 17 ^ e : ℕ) : ℚ) / (17 ^ e : ℕ) ≤ 1 + 1 / (17 : ℚ) ^ 8 := by
    have hpow : (17 : ℚ) ^ 8 ≤ (17 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hinv : (1 : ℚ) / (17 : ℚ) ^ e ≤ 1 / (17 : ℚ) ^ 8 :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hEq : ((1 + 17 ^ e : ℕ) : ℚ) / (17 ^ e : ℕ) = 1 + 1 / (17 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP (prime_dvd_prime_pow hz) hK0 E β hBd h4β
  have hleaf17 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 17 := fun q hq c hc h2 hd =>
    mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x ≤
      (w3 * w7 * w31 * w127) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun x =>
      if x = 3 then w3 else if x = 7 then w7 else if x = 31 then w31 else if x = 127 then w127 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), βM x := by
      refine prod_congr rfl fun x hx => ?_
      have hxP := hLP (mem_filter.mp hx).1
      by_cases e3 : x = 3; · subst e3; simp [βM, hw3.2 hxP]
      by_cases e7 : x = 7; · subst e7; simp [βM, hw7.2 hxP]
      by_cases e31 : x = 31; · subst e31; simp [βM, hw31.2 hxP]
      by_cases e127 : x = 127; · subst e127; simp [βM, hw127.2 hxP]
      simp [βM, e3, e7, e31, e127]
    rw [hEq]
    have hm_bound := mersenne_bound βM (L.filter (fun x => ¬ 17 ∣ x + 1))
      (fun x hx => (hP x (hLP (mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn17⟩ := mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn17 (hleaf17 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (mem_filter.mp hx).1
        have hxP := hLP hxL
        by_cases e3 : x = 3; · subst e3; rw [show βM 3 = w3 by simp [βM]]; rw [← hw3.2 hxP]; exact ⟨hpos 3 hxL, (hBd 3 hxP).2⟩
        by_cases e7 : x = 7; · subst e7; rw [show βM 7 = w7 by simp [βM]]; rw [← hw7.2 hxP]; exact ⟨hpos 7 hxL, (hBd 7 hxP).2⟩
        by_cases e31 : x = 31; · subst e31; rw [show βM 31 = w31 by simp [βM]]; rw [← hw31.2 hxP]; exact ⟨hpos 31 hxL, (hBd 31 hxP).2⟩
        by_cases e127 : x = 127; · subst e127; rw [show βM 127 = w127 by simp [βM]]; rw [← hw127.2 hxP]; exact ⟨hpos 127 hxL, (hBd 127 hxP).2⟩
        simp only [βM, if_neg e3, if_neg e7, if_neg e31, if_neg e127]
        exact ⟨hpos x hxL, (hBd x hxP).2⟩)
      (by
        rw [show βM 3 = w3 by simp [βM], show βM 7 = w7 by simp [βM],
            show βM 31 = w31 by simp [βM], show βM 127 = w127 by simp [βM]]
        exact ⟨hw3.1, hw7.1, hw31.1, hw127.1⟩)
    rw [show βM 3 = w3 by simp [βM], show βM 7 = w7 by simp [βM],
        show βM 31 = w31 by simp [βM], show βM 127 = w127 by simp [βM]] at hm_bound
    linarith
  set S := L.filter (fun x => 17 ∣ x + 1)
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (mem_filter.mp hq).1).le, (hBd q (hLP (mem_filter.mp hq).1)).2⟩
  have hM1 : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 12), β q ≤
      w67 * w271 * w1087 := by
    let β1 : ℕ → ℚ := fun x => if x = 67 then w67 else if x = 271 then w271 else if x = 1087 then w1087 else β x
    have hEq : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 12), β q =
        ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 1 ∧ padicValNat 2 (q + 1) ≤ 12), β1 q := by
      refine prod_congr rfl fun q hq => ?_
      have hqP := hLP (mem_filter.mp (mem_filter.mp hq).1).1
      by_cases e67 : q = 67; · subst e67; simp [β1, hw67.2 hqP]
      by_cases e271 : q = 271; · subst e271; simp [β1, hw271.2 hqP]
      by_cases e1087 : q = 1087; · subst e1087; simp [β1, hw1087.2 hqP]
      simp [β1, e67, e271, e1087]
    rw [hEq]
    have hsub := z17_j1_sub hP hLP hleaf17
    have h1 := prod_subset_one_le (f := β1) hsub
      (fun q hq => by
        by_cases e67 : q = 67; · subst e67; simp only [β1, if_pos rfl]; exact le_trans zero_le_one hw67.1
        by_cases e271 : q = 271; · subst e271; simp only [β1, if_neg e67, if_pos rfl]; exact le_trans zero_le_one hw271.1
        by_cases e1087 : q = 1087; · subst e1087; simp only [β1, if_neg e67, if_neg e271, if_pos rfl]; exact le_trans zero_le_one hw1087.1
        simp only [β1, if_neg e67, if_neg e271, if_neg e1087]
        exact (hβS q (mem_filter.mp hq).1).1)
      (fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · simp only [β1, if_pos rfl]; exact hw67.1
        · simp only [β1, if_neg (by decide : (271 : ℕ) ≠ 67), if_pos rfl]; exact hw271.1
        · simp only [β1, if_neg (by decide : (1087 : ℕ) ≠ 67), if_neg (by decide : (1087 : ℕ) ≠ 271), if_pos rfl]; exact hw1087.1)
    have h2 : ∏ q ∈ ({67, 271, 1087} : Finset ℕ), β1 q = w67 * w271 * w1087 := by
      rw [prod_insert (by decide : (67 : ℕ) ∉ ({271, 1087} : Finset ℕ)),
          prod_pair (by decide : (271 : ℕ) ≠ 1087)]
      simp only [β1, if_pos rfl, if_neg (by decide : (271 : ℕ) ≠ 67),
        if_neg (by decide : (1087 : ℕ) ≠ 67), if_neg (by decide : (1087 : ℕ) ≠ 271), if_true]
      ring
    exact h1.trans_eq h2
  have hM2 : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 2 ∧ padicValNat 2 (q + 1) ≤ 8), β q ≤
      w577 * w2311 := by
    let β2 : ℕ → ℚ := fun x => if x = 577 then w577 else if x = 2311 then w2311 else β x
    have hEq : ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 2 ∧ padicValNat 2 (q + 1) ≤ 8), β q =
        ∏ q ∈ S.filter (fun q => padicValNat 17 (q + 1) = 2 ∧ padicValNat 2 (q + 1) ≤ 8), β2 q := by
      refine prod_congr rfl fun q hq => ?_
      have hqP := hLP (mem_filter.mp (mem_filter.mp hq).1).1
      by_cases e577 : q = 577; · subst e577; simp [β2, hw577.2 hqP]
      by_cases e2311 : q = 2311; · subst e2311; simp [β2, hw2311.2 hqP]
      simp [β2, e577, e2311]
    rw [hEq]
    have hsub := z17_j2_sub hP hLP hleaf17
    have h1 := prod_subset_one_le (f := β2) hsub
      (fun q hq => by
        by_cases e577 : q = 577; · subst e577; simp only [β2, if_pos rfl]; exact le_trans zero_le_one hw577.1
        by_cases e2311 : q = 2311; · subst e2311; simp only [β2, if_neg e577, if_pos rfl]; exact le_trans zero_le_one hw2311.1
        simp only [β2, if_neg e577, if_neg e2311]
        exact (hβS q (mem_filter.mp hq).1).1)
      (fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · simp only [β2, if_pos rfl]; exact hw577.1
        · simp only [β2, if_neg (by decide : (2311 : ℕ) ≠ 577), if_pos rfl]; exact hw2311.1)
    have h2 : ∏ q ∈ ({577, 2311} : Finset ℕ), β2 q = w577 * w2311 := by
      rw [prod_pair (by decide : (577 : ℕ) ≠ 2311)]
      simp only [β2, if_pos rfl, if_neg (by decide : (2311 : ℕ) ≠ 577), if_true]
    exact h1.trans_eq h2
  have hM1_nn : 0 ≤ w67 * w271 * w1087 :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hw67.1) (le_trans zero_le_one hw271.1))
      (le_trans zero_le_one hw1087.1)
  have hM2_nn : 0 ≤ w577 * w2311 :=
    mul_nonneg (le_trans zero_le_one hw577.1) (le_trans zero_le_one hw2311.1)
  have hZ := z17_deep_peel β hP hLP hleaf17 hβS hM1_nn hM2_nn hM1 hM2
  have hM_nn : 0 ≤ (w3 * w7 * w31 * w127) * (2048 / 2047) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one hw3.1)
      (le_trans zero_le_one hw7.1)) (le_trans zero_le_one hw31.1))
      (le_trans zero_le_one hw127.1)) (by norm_num)
  have hX : ∏ x ∈ L, β x ≤ ((w3 * w7 * w31 * w127) * (2048 / 2047)) *
      (((w67 * w271 * w1087) * (69632 / 69630)) *
       ((w577 * w2311) * (73984 / 73982)) * (39304 / 39302) * (83521 / 83518)) := by
    rw [← prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (prod_nonneg fun q hq => (hβS q hq).1) hM_nn
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := prod_nonneg fun x hx => (hpos x hx).le
  have h2m_nn : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m :=
    add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (by norm_num) m))
  have h17_nn : (0 : ℚ) ≤ 1 + 1 / (17 : ℚ) ^ 8 := by norm_num
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK h2m_nn) hprod_nn)
  have hR_nn : 0 ≤ ((w3 * w7 * w31 * w127) * (2048 / 2047)) *
      (((w67 * w271 * w1087) * (69632 / 69630)) *
       ((w577 * w2311) * (73984 / 73982)) * (39304 / 39302) * (83521 / 83518)) :=
    mul_nonneg hM_nn (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM1_nn (by norm_num))
      (mul_nonneg hM2_nn (by norm_num))) (by norm_num)) (by norm_num))
  exact close_at hm (hmain1.trans (mul_le_mul_of_nonneg_left hX (mul_nonneg h2m_nn h17_nn)))
    h17_nn hR_nn hnum

-- Section 5. Match-based weight tables (definitional evaluation, no nested if-blowup).

private def betaP1 (b13 b7 : ℚ) : ℕ → ℚ
  | 3 => (4 / 3) * ((12 / 11) * ((44 / 43) * ((1118 / 1117) * (37978 / 37976))))
  | 11 => (12 / 11) * ((44 / 43) * ((1118 / 1117) * (37978 / 37976)))
  | 43 => (44 / 43) * ((1118 / 1117) * (37978 / 37976))
  | 1117 => (1118 / 1117) * (37978 / 37976)
  | 7 => b7
  | 13 => b13
  | 103 => (104 / 103) * ((824 / 823) * (21398 / 21396))
  | 823 => (824 / 823) * (21398 / 21396)
  | 883 => (884 / 883) * (30022 / 30020)
  | 31 => (32 / 31) * ((62 / 61) * ((488 / 487) * (15584 / 15582)))
  | 61 => (62 / 61) * ((488 / 487) * (15584 / 15582))
  | 487 => (488 / 487) * (15584 / 15582)
  | 127 => (128 / 127) * ((3302 / 3301) * (26408 / 26406))
  | 3301 => (3302 / 3301) * (26408 / 26406)
  | 67 => (68 / 67) * (2144 / 2142)
  | 1741 => (1742 / 1741) * (55712 / 55710)
  | 271 => (272 / 271) * ((542 / 541) * (4328 / 4326))
  | 541 => (542 / 541) * (4328 / 4326)
  | 1087 => (1088 / 1087) * (36958 / 36956)
  | 577 => (578 / 577) * ((1154 / 1153) * (39202 / 39200))
  | 1153 => (1154 / 1153) * (39202 / 39200)
  | 2311 => (2312 / 2311) * ((4622 / 4621) * (9242 / 9240))
  | 4621 => (4622 / 4621) * (9242 / 9240)
  | x => ((x : ℚ) + 1) / ((x : ℚ) - 1)

private def betaP2 (b103 b13 b7 b61 b31 : ℚ) : ℕ → ℚ
  | 3 => (4 / 3) * ((12 / 11) * ((44 / 43) * (5504 / 5502)))
  | 11 => (12 / 11) * ((44 / 43) * (5504 / 5502))
  | 43 => (44 / 43) * (5504 / 5502)
  | 7 => b7
  | 13 => b13
  | 103 => b103
  | 823 => (824 / 823) * (27982 / 27980)
  | 31 => b31
  | 61 => b61
  | 487 => (488 / 487) * (15584 / 15582)
  | 1951 => (1952 / 1951) * (15608 / 15606)
  | 127 => (128 / 127) * (15494 / 15492)
  | 67 => (68 / 67) * ((2144 / 2143) * (72862 / 72860))
  | 2143 => (2144 / 2143) * (72862 / 72860)
  | 271 => (272 / 271) * ((542 / 541) * ((4328 / 4327) * (147118 / 147116)))
  | 541 => (542 / 541) * ((4328 / 4327) * (147118 / 147116))
  | 4327 => (4328 / 4327) * (147118 / 147116)
  | 1087 => (1088 / 1087) * (36958 / 36956)
  | 577 => (578 / 577) * ((1154 / 1153) * (39202 / 39200))
  | 1153 => (1154 / 1153) * (39202 / 39200)
  | 2311 => (2312 / 2311) * ((4622 / 4621) * ((9242 / 9241) * (18482 / 18480)))
  | 4621 => (4622 / 4621) * ((9242 / 9241) * (18482 / 18480))
  | 9241 => (9242 / 9241) * (18482 / 18480)
  | x => ((x : ℚ) + 1) / ((x : ℚ) - 1)

private lemma b1_3 (b13 b7 : ℚ) : betaP1 b13 b7 3 = (4 / 3) * ((12 / 11) * ((44 / 43) * ((1118 / 1117) * (37978 / 37976)))) := rfl
private lemma b1_11 (b13 b7 : ℚ) : betaP1 b13 b7 11 = (12 / 11) * ((44 / 43) * ((1118 / 1117) * (37978 / 37976))) := rfl
private lemma b1_43 (b13 b7 : ℚ) : betaP1 b13 b7 43 = (44 / 43) * ((1118 / 1117) * (37978 / 37976)) := rfl
private lemma b1_1117 (b13 b7 : ℚ) : betaP1 b13 b7 1117 = (1118 / 1117) * (37978 / 37976) := rfl
private lemma b1_7 (b13 b7 : ℚ) : betaP1 b13 b7 7 = b7 := rfl
private lemma b1_13 (b13 b7 : ℚ) : betaP1 b13 b7 13 = b13 := rfl
private lemma b1_103 (b13 b7 : ℚ) : betaP1 b13 b7 103 = (104 / 103) * ((824 / 823) * (21398 / 21396)) := rfl
private lemma b1_823 (b13 b7 : ℚ) : betaP1 b13 b7 823 = (824 / 823) * (21398 / 21396) := rfl
private lemma b1_883 (b13 b7 : ℚ) : betaP1 b13 b7 883 = (884 / 883) * (30022 / 30020) := rfl
private lemma b1_31 (b13 b7 : ℚ) : betaP1 b13 b7 31 = (32 / 31) * ((62 / 61) * ((488 / 487) * (15584 / 15582))) := rfl
private lemma b1_61 (b13 b7 : ℚ) : betaP1 b13 b7 61 = (62 / 61) * ((488 / 487) * (15584 / 15582)) := rfl
private lemma b1_487 (b13 b7 : ℚ) : betaP1 b13 b7 487 = (488 / 487) * (15584 / 15582) := rfl
private lemma b1_127 (b13 b7 : ℚ) : betaP1 b13 b7 127 = (128 / 127) * ((3302 / 3301) * (26408 / 26406)) := rfl
private lemma b1_3301 (b13 b7 : ℚ) : betaP1 b13 b7 3301 = (3302 / 3301) * (26408 / 26406) := rfl
private lemma b1_67 (b13 b7 : ℚ) : betaP1 b13 b7 67 = (68 / 67) * (2144 / 2142) := rfl
private lemma b1_1741 (b13 b7 : ℚ) : betaP1 b13 b7 1741 = (1742 / 1741) * (55712 / 55710) := rfl
private lemma b1_271 (b13 b7 : ℚ) : betaP1 b13 b7 271 = (272 / 271) * ((542 / 541) * (4328 / 4326)) := rfl
private lemma b1_541 (b13 b7 : ℚ) : betaP1 b13 b7 541 = (542 / 541) * (4328 / 4326) := rfl
private lemma b1_1087 (b13 b7 : ℚ) : betaP1 b13 b7 1087 = (1088 / 1087) * (36958 / 36956) := rfl
private lemma b1_577 (b13 b7 : ℚ) : betaP1 b13 b7 577 = (578 / 577) * ((1154 / 1153) * (39202 / 39200)) := rfl
private lemma b1_1153 (b13 b7 : ℚ) : betaP1 b13 b7 1153 = (1154 / 1153) * (39202 / 39200) := rfl
private lemma b1_2311 (b13 b7 : ℚ) : betaP1 b13 b7 2311 = (2312 / 2311) * ((4622 / 4621) * (9242 / 9240)) := rfl
private lemma b1_4621 (b13 b7 : ℚ) : betaP1 b13 b7 4621 = (4622 / 4621) * (9242 / 9240) := rfl
private lemma b2_3 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 3 = (4 / 3) * ((12 / 11) * ((44 / 43) * (5504 / 5502))) := rfl
private lemma b2_11 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 11 = (12 / 11) * ((44 / 43) * (5504 / 5502)) := rfl
private lemma b2_43 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 43 = (44 / 43) * (5504 / 5502) := rfl
private lemma b2_7 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 7 = b7 := rfl
private lemma b2_13 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 13 = b13 := rfl
private lemma b2_103 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 103 = b103 := rfl
private lemma b2_823 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 823 = (824 / 823) * (27982 / 27980) := rfl
private lemma b2_31 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 31 = b31 := rfl
private lemma b2_61 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 61 = b61 := rfl
private lemma b2_487 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 487 = (488 / 487) * (15584 / 15582) := rfl
private lemma b2_1951 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 1951 = (1952 / 1951) * (15608 / 15606) := rfl
private lemma b2_127 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 127 = (128 / 127) * (15494 / 15492) := rfl
private lemma b2_67 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 67 = (68 / 67) * ((2144 / 2143) * (72862 / 72860)) := rfl
private lemma b2_2143 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 2143 = (2144 / 2143) * (72862 / 72860) := rfl
private lemma b2_271 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 271 = (272 / 271) * ((542 / 541) * ((4328 / 4327) * (147118 / 147116))) := rfl
private lemma b2_541 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 541 = (542 / 541) * ((4328 / 4327) * (147118 / 147116)) := rfl
private lemma b2_4327 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 4327 = (4328 / 4327) * (147118 / 147116) := rfl
private lemma b2_1087 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 1087 = (1088 / 1087) * (36958 / 36956) := rfl
private lemma b2_577 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 577 = (578 / 577) * ((1154 / 1153) * (39202 / 39200)) := rfl
private lemma b2_1153 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 1153 = (1154 / 1153) * (39202 / 39200) := rfl
private lemma b2_2311 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 2311 = (2312 / 2311) * ((4622 / 4621) * ((9242 / 9241) * (18482 / 18480))) := rfl
private lemma b2_4621 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 4621 = (4622 / 4621) * ((9242 / 9241) * (18482 / 18480)) := rfl
private lemma b2_9241 (b103 b13 b7 b61 b31 : ℚ) : betaP2 b103 b13 b7 b61 b31 9241 = (9242 / 9241) * (18482 / 18480) := rfl

private lemma betaP1_eq_default {b13 b7 : ℚ} {c : ℕ}
    (hc : c ∉ ({3, 11, 43, 1117, 7, 13, 103, 823, 883, 31, 61, 487, 127, 3301, 67, 1741,
      271, 541, 1087, 577, 1153, 2311, 4621} : Finset ℕ)) :
    betaP1 b13 b7 c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  unfold betaP1; split <;> first | rfl | exact False.elim (hc (by decide))

private lemma betaP2_eq_default {b103 b13 b7 b61 b31 : ℚ} {c : ℕ}
    (hc : c ∉ ({3, 11, 43, 7, 13, 103, 823, 31, 61, 487, 1951, 127, 67, 2143,
      271, 541, 4327, 1087, 577, 1153, 2311, 4621, 9241} : Finset ℕ)) :
    betaP2 b103 b13 b7 b61 b31 c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  unfold betaP2; split <;> first | rfl | exact False.elim (hc (by decide))

private lemma betaP1_bd {b13 b7 : ℚ} (h13 : 14 / 13 ≤ b13 ∧ b13 ≤ 14 / 12)
    (h7 : 8 / 7 ≤ b7 ∧ b7 ≤ 8 / 6) {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ betaP1 b13 b7 p ∧ betaP1 b13 b7 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases hmem : p ∈ ({3, 11, 43, 1117, 7, 13, 103, 823, 883, 31, 61, 487, 127, 3301, 67, 1741,
      271, 541, 1087, 577, 1153, 2311, 4621} : Finset ℕ)
  · simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [b1_3, b1_11, b1_43, b1_1117, b1_7, b1_13, b1_103, b1_823, b1_883, b1_31, b1_61, b1_487, b1_127, b1_3301, b1_67, b1_1741, b1_271, b1_541, b1_1087, b1_577, b1_1153, b1_2311, b1_4621]; norm_num; try (constructor <;> linarith))
  · rw [betaP1_eq_default hmem]
    exact ⟨one_add_le_B hp.two_le, le_refl _⟩

private lemma betaP2_bd {b103 b13 b7 b61 b31 : ℚ}
    (h103 : 104 / 103 ≤ b103 ∧ b103 ≤ 104 / 102)
    (h13 : 14 / 13 ≤ b13 ∧ b13 ≤ 14 / 12)
    (h7 : 8 / 7 ≤ b7 ∧ b7 ≤ 8 / 6)
    (h61 : 62 / 61 ≤ b61 ∧ b61 ≤ 62 / 60)
    (h31 : 32 / 31 ≤ b31 ∧ b31 ≤ 32 / 30)
    {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ betaP2 b103 b13 b7 b61 b31 p ∧
      betaP2 b103 b13 b7 b61 b31 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases hmem : p ∈ ({3, 11, 43, 7, 13, 103, 823, 31, 61, 487, 1951, 127, 67, 2143,
      271, 541, 4327, 1087, 577, 1153, 2311, 4621, 9241} : Finset ℕ)
  · simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [b2_3, b2_11, b2_43, b2_7, b2_13, b2_103, b2_823, b2_31, b2_61, b2_487, b2_1951, b2_127, b2_67, b2_2143, b2_271, b2_541, b2_4327, b2_1087, b2_577, b2_1153, b2_2311, b2_4621, b2_9241]; norm_num; try (constructor <;> linarith))
  · rw [betaP2_eq_default hmem]
    exact ⟨one_add_le_B hp.two_le, le_refl _⟩

private lemma prime_not_dvd_small {c : ℕ} (hc : c.Prime) (hc13 : 13 ≤ c) :
    ¬ c ∣ 14 ∧ ¬ c ∣ 44 ∧ (c ≠ 31 → ¬ c ∣ 62) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have h14 : 14 = 2 * 7 := rfl
    rw [h14] at hd
    rcases hc.dvd_mul.mp hd with h2 | h7
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2; omega
    · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h7; omega
  · intro hd
    have h44 : 44 = 2 ^ 2 * 11 := rfl
    rw [h44] at hd
    rcases hc.dvd_mul.mp hd with h2 | h11
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2); omega
    · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h11; omega
  · intro hne31 hd
    have h62 : 62 = 2 * 31 := rfl
    rw [h62] at hd
    rcases hc.dvd_mul.mp hd with h2 | h31
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2; omega
    · exact hne31 ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h31)

private lemma prime_not_dvd_104 {c : ℕ} (hc : c.Prime) (hc43 : 43 ≤ c) : ¬ c ∣ 104 := by
  intro hd
  have h104 : 104 = 2 ^ 3 * 13 := rfl
  rw [h104] at hd
  rcases hc.dvd_mul.mp hd with h2 | h13
  · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2); omega
  · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h13; omega

-- Section 6. Phase 1 (force 67 and 103) and Phase 2/3 (force 127, and under ¬ 271 force 577 and 487 ∨ 823).

private lemma force_67_103 {m e : ℕ} {P : Finset ℕ}
    (he : 8 ≤ e) (hm : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * (17 ^ e) * ∏ p ∈ P, p) :
    67 ∈ P ∧ 103 ∈ P := by
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hF1, _, hF3, _, _, hF6, _, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 11 := fun p hp hd =>
    hF3 3 Nat.prime_three (by norm_num) (by decide) p hp 11 h11 hd (by decide)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp hd =>
    hF3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by decide)
  have h11u : ∀ p ∈ P, 11 ∣ p + 1 → p = 43 := fun p hp hd =>
    hF3 11 (by norm_num) (by norm_num) (by decide) p hp 43 h43 hd (by decide)
  have h31u : ∀ p ∈ P, 31 ∣ p + 1 → p = 61 := fun p hp hd =>
    hF3 31 (by norm_num) (by norm_num) (by decide) p hp 61 h61 hd (by decide)
  have hchild : ∀ {c p : ℕ}, c.Prime → 13 ≤ c → c ≠ 31 → p ∈ P → c ∣ p + 1 →
      p % 3 = 1 ∧
      ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1 := by
    intro c p hc hc13 hc31 hp hd
    have hge : 13 ≤ p + 1 := le_trans hc13 (Nat.le_of_dvd (by omega) hd)
    obtain ⟨hnd14, hnd44, hnd62⟩ := prime_not_dvd_small hc hc13
    exact child_bad_primes hP h5P h11 h13 h43 h61 hF1 hF3 hp
      (by omega) (by omega) (fun h => hnd14 (by rw [h] at hd; exact hd)) (fun h => hnd44 (by rw [h] at hd; exact hd))
      (fun h => hnd62 hc31 (by rw [h] at hd; exact hd))
  have run_p1 (no67 no103 : Prop) [Decidable no67] [Decidable no103]
      (hno67 : no67 → 67 ∉ P) (hno103 : no103 → 103 ∉ P)
      (b13 b7 w67 : ℚ)
      (hb13 : b13 = if no103 then (14 / 13) * (1664 / 1662)
        else (14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))))
      (hb7 : b7 = (8 / 7) * b13)
      (hw67 : w67 = if no67 then 1 else (68 / 67) * (2144 / 2142))
      (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 8) *
        ((((betaP1 b13 b7 3) * b7 * (betaP1 b13 b7 31) * (betaP1 b13 b7 127)) * (2048 / 2047)) *
          (((w67 * (betaP1 b13 b7 271) * (betaP1 b13 b7 1087)) * (69632 / 69630)) *
           (((betaP1 b13 b7 577) * (betaP1 b13 b7 2311)) * (73984 / 73982)) *
           (39304 / 39302) * (83521 / 83518))) < 2) : False := by
    have h13_bd : 14 / 13 ≤ b13 ∧ b13 ≤ 14 / 12 := by
      rw [hb13]; by_cases h : no103 <;> simp only [if_pos, h] <;> norm_num
    have h7_bd : 8 / 7 ≤ b7 ∧ b7 ≤ 8 / 6 := by
      rw [hb7, hb13]; by_cases h : no103 <;> simp only [if_pos, h] <;> norm_num
    have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ betaP1 b13 b7 p ∧
        betaP1 b13 b7 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
      fun p hp => betaP1_bd h13_bd h7_bd (hP p hp).1
    have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        betaP1 b13 b7 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * betaP1 b13 b7 p ≤ betaP1 b13 b7 c := by
      intro p hp c hc hd _ hne
      have hpp := (hP p hp).1; have hp2 := (hP p hp).2; have hwp := (hBd p hp).2
      by_cases hmem : c ∈ ({3, 11, 43, 1117, 7, 13, 103, 823, 883, 31, 61, 487, 127, 3301, 67, 1741, 271, 541, 1087, 577, 1153, 2311, 4621} : Finset ℕ)
      · simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have := h3u p hp hd; subst this; simp only [b1_3, b1_11]; norm_num
        · have := h11u p hp hd; subst this; simp only [b1_11, b1_43]; norm_num
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 43 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_43_p1 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_43, b1_1117]; norm_num
          · exact far_step (c := 43) (N := 5503) (by norm_num) hfar hwp (by simp only [b1_43]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 1117 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 1117) (N := 37977) (by norm_num) (step_1117 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_1117]; norm_num)
        · have := h7u p hp hd; subst this; simp only [b1_7, b1_13]; rw [hb7]; exact le_of_eq (by ring)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 13 (by norm_num) (by norm_num) (by decide) p hp
          by_cases h103c : no103
          · have hb13' : betaP1 b13 b7 13 = (14 / 13) * (1664 / 1662) := by simp only [b1_13]; rw [hb13, if_pos h103c]
            rw [hb13']
            rcases step_13_p1 hpp hp2 hp3 hd hsq hbad with rfl | rfl | rfl | hfar
            · exact False.elim (hno103 h103c hp)
            · simp only [b1_883]; norm_num
            · simp only [b1_1117]; norm_num
            · exact far_step (c := 13) (N := 1663) (by norm_num) hfar hwp (by norm_num)
          · have hb13' : betaP1 b13 b7 13 = (14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))) := by
              simp only [b1_13]; rw [hb13, if_neg h103c]
            rw [hb13']
            rcases step_13_p1 hpp hp2 hp3 hd hsq hbad with rfl | rfl | rfl | hfar
            · simp only [b1_103]; norm_num
            · simp only [b1_883]; norm_num
            · simp only [b1_1117]; norm_num
            · exact far_step (c := 13) (N := 1663) (by norm_num) hfar hwp (by norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 103 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_103_p1 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_103, b1_823]; norm_num
          · exact far_step (c := 103) (N := 2677) (by norm_num) hfar hwp (by simp only [b1_103]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 823 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 823) (N := 21397) (by norm_num) (step_823_p1 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_823]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 883 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 883) (N := 30021) (by norm_num) (step_883 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_883]; norm_num)
        · have := h31u p hp hd; subst this; simp only [b1_31, b1_61]; norm_num
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 61 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_61_p1 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_61, b1_487]; norm_num
          · exact far_step (c := 61) (N := 1951) (by norm_num) hfar hwp (by simp only [b1_61]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 487 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 487) (N := 15583) (by norm_num) (step_487 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_487]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 127 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_127_p1 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_127, b1_3301]; norm_num
          · exact far_step (c := 127) (N := 15493) (by norm_num) hfar hwp (by simp only [b1_127]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 3301 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 3301) (N := 26407) (by norm_num) (step_3301 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_3301]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 67 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_67_p1 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_67, b1_1741]; norm_num
          · exact far_step (c := 67) (N := 2143) (by norm_num) hfar hwp (by simp only [b1_67]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 1741 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 1741) (N := 55711) (by norm_num) (step_1741 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_1741]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 271 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_271 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_271, b1_541]; norm_num
          · exact far_step (c := 271) (N := 18427) (by norm_num) hfar hwp (by simp only [b1_271]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 541 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 541) (N := 4327) (by norm_num) (step_541_p1 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_541]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 1087 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 1087) (N := 36957) (by norm_num) (step_1087 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_1087]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 577 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_577 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_577, b1_1153]; norm_num
          · exact far_step (c := 577) (N := 70393) (by norm_num) hfar hwp (by simp only [b1_577]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 1153 (by norm_num) (by norm_num) (by decide) p hp
          exact far_step (c := 1153) (N := 39201) (by norm_num) (step_1153 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b1_1153]; norm_num)
        · obtain ⟨hp3, hbad⟩ := hchild (by norm_num) (by norm_num) (by norm_num) hp hd
          have hsq := hF6 2311 (by norm_num) (by norm_num) (by decide) p hp
          rcases step_2311 hpp hp2 hp3 hd hsq hbad with rfl | hfar
          · simp only [b1_2311, b1_4621]; norm_num
          · exact far_step (c := 2311) (N := 73951) (by norm_num) hfar hwp (by simp only [b1_2311]; norm_num)
        · exact far_step (c := 4621) (N := 9241) (by norm_num) (step_4621_p1 hpp hp2 hd) hwp (by simp only [b1_4621]; norm_num)
      · exact False.elim (hne (betaP1_eq_default hmem))
    exact run_peeled_kill he hm hP E (betaP1 b13 b7) hBd h4β
      (betaP1 b13 b7 3) b7 (betaP1 b13 b7 31) (betaP1 b13 b7 127) w67
      (betaP1 b13 b7 271) (betaP1 b13 b7 1087) (betaP1 b13 b7 577) (betaP1 b13 b7 2311)
      ⟨by simp only [b1_3]; norm_num, fun _ => rfl⟩
      ⟨by linarith [h7_bd.1], fun _ => rfl⟩
      ⟨by simp only [b1_31]; norm_num, fun _ => rfl⟩
      ⟨by simp only [b1_127]; norm_num, fun _ => rfl⟩
      ⟨by rw [hw67]; by_cases h : no67 <;> simp only [if_pos, h] <;> norm_num,
       fun h67P => by have hn : ¬ no67 := fun h => hno67 h h67P; simp only [b1_67]; rw [hw67, if_neg hn]⟩
      ⟨by simp only [b1_271]; norm_num, fun _ => rfl⟩
      ⟨by simp only [b1_1087]; norm_num, fun _ => rfl⟩
      ⟨by simp only [b1_577]; norm_num, fun _ => rfl⟩
      ⟨by simp only [b1_2311]; norm_num, fun _ => rfl⟩
      hnum
  have h67P : 67 ∈ P := by
    by_contra h67n
    exact run_p1 True False (fun _ => h67n) False.elim
      ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396))))
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (21398 / 21396)))))
      1 (by simp) rfl (by simp) (by simp only [b1_3, b1_31, b1_127, b1_271, b1_1087, b1_577, b1_2311]; norm_num)
  have h103P : 103 ∈ P := by
    by_contra h103n
    exact run_p1 False True False.elim (fun _ => h103n)
      ((14 / 13) * (1664 / 1662))
      ((8 / 7) * ((14 / 13) * (1664 / 1662)))
      ((68 / 67) * (2144 / 2142)) (by simp) rfl (by simp) (by simp only [b1_3, b1_31, b1_127, b1_271, b1_1087, b1_577, b1_2311]; norm_num)
  exact ⟨h67P, h103P⟩

private lemma force_p2_core {m m0 e : ℕ} {P : Finset ℕ}
    (he : 8 ≤ e) (hm : m0 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P) (h103 : 103 ∈ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * (17 ^ e) * ∏ p ∈ P, p)
    (no127 no271 no577 no487 no823 : Prop)
    [Decidable no127] [Decidable no271] [Decidable no577] [Decidable no487] [Decidable no823]
    (hno127 : no127 → 127 ∉ P) (hno271 : no271 → 271 ∉ P)
    (hno577 : no577 → 577 ∉ P) (hno487 : no487 → 487 ∉ P) (hno823 : no823 → 823 ∉ P)
    (b103 b13 b7 b61 b31 w127 w271 w577 : ℚ)
    (hb103 : b103 = if no823 then (104 / 103) * (13184 / 13182)
      else (104 / 103) * ((824 / 823) * (27982 / 27980)))
    (hb13 : b13 = (14 / 13) * b103)
    (hb7 : b7 = (8 / 7) * b13)
    (hb61 : b61 = if no487 then (62 / 61) * ((1952 / 1951) * (15608 / 15606))
      else (62 / 61) * ((488 / 487) * (15584 / 15582)))
    (hb31 : b31 = (32 / 31) * b61)
    (hw127 : w127 = if no127 then 1 else (128 / 127) * (15494 / 15492))
    (hw271 : w271 = if no271 then 1 else (272 / 271) * ((542 / 541) * ((4328 / 4327) * (147118 / 147116))))
    (hw577 : w577 = if no577 then 1 else (578 / 577) * ((1154 / 1153) * (39202 / 39200)))
    (hnum : (1 + 1 / (2 : ℚ) ^ m0) * (1 + 1 / (17 : ℚ) ^ 8) *
      ((((betaP2 b103 b13 b7 b61 b31 3) * b7 * b31 * w127) * (2048 / 2047)) *
        ((((betaP2 b103 b13 b7 b61 b31 67) * w271 * (betaP2 b103 b13 b7 b61 b31 1087)) * (69632 / 69630)) *
         ((w577 * (betaP2 b103 b13 b7 b61 b31 2311)) * (73984 / 73982)) *
         (39304 / 39302) * (83521 / 83518))) < 2) : False := by
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hF1, _, hF3, _, _, hF6, _, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 11 := fun p hp hd =>
    hF3 3 Nat.prime_three (by norm_num) (by decide) p hp 11 h11 hd (by decide)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp hd =>
    hF3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by decide)
  have h11u : ∀ p ∈ P, 11 ∣ p + 1 → p = 43 := fun p hp hd =>
    hF3 11 (by norm_num) (by norm_num) (by decide) p hp 43 h43 hd (by decide)
  have h13u : ∀ p ∈ P, 13 ∣ p + 1 → p = 103 := fun p hp hd =>
    hF3 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by decide)
  have h31u : ∀ p ∈ P, 31 ∣ p + 1 → p = 61 := fun p hp hd =>
    hF3 31 (by norm_num) (by norm_num) (by decide) p hp 61 h61 hd (by decide)
  have hchild : ∀ {c p : ℕ}, c.Prime → 43 ≤ c → p ∈ P → c ∣ p + 1 →
      p % 3 = 1 ∧ ¬ 13 ∣ p + 1 ∧
      ∀ r ∈ ({3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 47, 53, 59} : Finset ℕ), ¬ r ∣ p + 1 := by
    intro c p hc hc43 hp hd
    have hge : 43 ≤ p + 1 := le_trans hc43 (Nat.le_of_dvd (by omega) hd)
    obtain ⟨hnd14, hnd44, hnd62⟩ := prime_not_dvd_small hc (by omega)
    have hnd104 := prime_not_dvd_104 hc hc43
    have hne103 : p ≠ 103 := fun h => hnd104 (by rw [h] at hd; exact hd)
    have h13nd : ¬ 13 ∣ p + 1 := fun h13d => hne103 (h13u p hp h13d)
    obtain ⟨hp3, hbad⟩ := child_bad_primes hP h5P h11 h13 h43 h61 hF1 hF3 hp
      (by omega) (by omega) (fun h => hnd14 (by rw [h] at hd; exact hd)) (fun h => hnd44 (by rw [h] at hd; exact hd))
      (fun h => hnd62 (by omega) (by rw [h] at hd; exact hd))
    exact ⟨hp3, h13nd, hbad⟩
  have h103_bd : 104 / 103 ≤ b103 ∧ b103 ≤ 104 / 102 := by
    rw [hb103]; by_cases h : no823 <;> simp only [if_pos, h] <;> norm_num
  have h13_bd : 14 / 13 ≤ b13 ∧ b13 ≤ 14 / 12 := by
    rw [hb13, hb103]; by_cases h : no823 <;> simp only [if_pos, h] <;> norm_num
  have h7_bd : 8 / 7 ≤ b7 ∧ b7 ≤ 8 / 6 := by
    rw [hb7, hb13, hb103]; by_cases h : no823 <;> simp only [if_pos, h] <;> norm_num
  have h61_bd : 62 / 61 ≤ b61 ∧ b61 ≤ 62 / 60 := by
    rw [hb61]; by_cases h : no487 <;> simp only [if_pos, h] <;> norm_num
  have h31_bd : 32 / 31 ≤ b31 ∧ b31 ≤ 32 / 30 := by
    rw [hb31, hb61]; by_cases h : no487 <;> simp only [if_pos, h] <;> norm_num
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ betaP2 b103 b13 b7 b61 b31 p ∧
      betaP2 b103 b13 b7 b61 b31 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => betaP2_bd h103_bd h13_bd h7_bd h61_bd h31_bd (hP p hp).1
  have h4β : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      betaP2 b103 b13 b7 b61 b31 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * betaP2 b103 b13 b7 b61 b31 p ≤ betaP2 b103 b13 b7 b61 b31 c := by
    intro p hp c hc hd _ hne
    have hpp := (hP p hp).1; have hp2 := (hP p hp).2; have hwp := (hBd p hp).2
    by_cases hmem : c ∈ ({3, 11, 43, 7, 13, 103, 823, 31, 61, 487, 1951, 127, 67, 2143, 271, 541, 4327, 1087, 577, 1153, 2311, 4621, 9241} : Finset ℕ)
    · simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := h3u p hp hd; subst this; simp only [b2_3, b2_11]; norm_num
      · have := h11u p hp hd; subst this; simp only [b2_11, b2_43]; norm_num
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 43 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 43) (N := 5503) (by norm_num) (step_43_p2 hpp hp2 hp3 hd hsq h13nd hbad) hwp (by simp only [b2_43]; norm_num)
      · have := h7u p hp hd; subst this; simp only [b2_7, b2_13]; rw [hb7]; exact le_of_eq (by ring)
      · have := h13u p hp hd; subst this; simp only [b2_13, b2_103]; rw [hb13]; exact le_of_eq (by ring)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 103 (by norm_num) (by norm_num) (by decide) p hp
        by_cases h823c : no823
        · have h103' : betaP2 b103 b13 b7 b61 b31 103 = (104 / 103) * (13184 / 13182) := by
            simp only [b2_103]; rw [hb103, if_pos h823c]
          rw [h103']
          rcases step_103_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | hfar
          · exact False.elim (hno823 h823c hp)
          · exact far_step (c := 103) (N := 13183) (by norm_num) hfar hwp (by norm_num)
        · have h103' : betaP2 b103 b13 b7 b61 b31 103 = (104 / 103) * ((824 / 823) * (27982 / 27980)) := by
            simp only [b2_103]; rw [hb103, if_neg h823c]
          rw [h103']
          rcases step_103_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | hfar
          · simp only [b2_823]; norm_num
          · exact far_step (c := 103) (N := 13183) (by norm_num) hfar hwp (by norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 823 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 823) (N := 27981) (by norm_num) (step_823_p2 hpp hp2 hp3 hd hsq h13nd hbad) hwp (by simp only [b2_823]; norm_num)
      · have := h31u p hp hd; subst this; simp only [b2_31, b2_61]; rw [hb31]; exact le_of_eq (by ring)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 61 (by norm_num) (by norm_num) (by decide) p hp
        by_cases h487c : no487
        · have h61' : betaP2 b103 b13 b7 b61 b31 61 = (62 / 61) * ((1952 / 1951) * (15608 / 15606)) := by
            simp only [b2_61]; rw [hb61, if_pos h487c]
          rw [h61']
          rcases step_61_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | rfl | hfar
          · exact False.elim (hno487 h487c hp)
          · simp only [b2_1951]; norm_num
          · exact far_step (c := 61) (N := 7929) (by norm_num) hfar hwp (by norm_num)
        · have h61' : betaP2 b103 b13 b7 b61 b31 61 = (62 / 61) * ((488 / 487) * (15584 / 15582)) := by
            simp only [b2_61]; rw [hb61, if_neg h487c]
          rw [h61']
          rcases step_61_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | rfl | hfar
          · simp only [b2_487]; norm_num
          · simp only [b2_1951]; norm_num
          · exact far_step (c := 61) (N := 7929) (by norm_num) hfar hwp (by norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 487 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 487) (N := 15583) (by norm_num) (step_487 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b2_487]; norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 1951 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 1951) (N := 15607) (by norm_num) (step_1951 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b2_1951]; norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 127 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 127) (N := 15493) (by norm_num) (step_127_p2 hpp hp2 hp3 hd hsq h13nd hbad) hwp (by simp only [b2_127]; norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 67 (by norm_num) (by norm_num) (by decide) p hp
        rcases step_67_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | hfar
        · simp only [b2_67, b2_2143]; norm_num
        · exact far_step (c := 67) (N := 8709) (by norm_num) hfar hwp (by simp only [b2_67]; norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 2143 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 2143) (N := 72861) (by norm_num) (step_2143_p2 hpp hp2 hp3 hd hsq h13nd hbad) hwp (by simp only [b2_2143]; norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 271 (by norm_num) (by norm_num) (by decide) p hp
        rcases step_271 hpp hp2 hp3 hd hsq hbad with rfl | hfar
        · simp only [b2_271, b2_541]; norm_num
        · exact far_step (c := 271) (N := 18427) (by norm_num) hfar hwp (by simp only [b2_271]; norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 541 (by norm_num) (by norm_num) (by decide) p hp
        rcases step_541_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | hfar
        · simp only [b2_541, b2_4327]; norm_num
        · exact far_step (c := 541) (N := 36787) (by norm_num) hfar hwp (by simp only [b2_541]; norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 4327 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 4327) (N := 147117) (by norm_num) (step_4327_p2 hpp hp2 hp3 hd hsq h13nd hbad) hwp (by simp only [b2_4327]; norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 1087 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 1087) (N := 36957) (by norm_num) (step_1087 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b2_1087]; norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 577 (by norm_num) (by norm_num) (by decide) p hp
        rcases step_577 hpp hp2 hp3 hd hsq hbad with rfl | hfar
        · simp only [b2_577, b2_1153]; norm_num
        · exact far_step (c := 577) (N := 70393) (by norm_num) hfar hwp (by simp only [b2_577]; norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 1153 (by norm_num) (by norm_num) (by decide) p hp
        exact far_step (c := 1153) (N := 39201) (by norm_num) (step_1153 hpp hp2 hp3 hd hsq hbad) hwp (by simp only [b2_1153]; norm_num)
      · obtain ⟨hp3, _, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 2311 (by norm_num) (by norm_num) (by decide) p hp
        rcases step_2311 hpp hp2 hp3 hd hsq hbad with rfl | hfar
        · simp only [b2_2311, b2_4621]; norm_num
        · exact far_step (c := 2311) (N := 73951) (by norm_num) hfar hwp (by simp only [b2_2311]; norm_num)
      · obtain ⟨hp3, h13nd, hbad⟩ := hchild (by norm_num) (by norm_num) hp hd
        have hsq := hF6 4621 (by norm_num) (by norm_num) (by decide) p hp
        rcases step_4621_p2 hpp hp2 hp3 hd hsq h13nd hbad with rfl | hfar
        · simp only [b2_4621, b2_9241]; norm_num
        · exact far_step (c := 4621) (N := 314227) (by norm_num) hfar hwp (by simp only [b2_4621]; norm_num)
      · exact far_step (c := 9241) (N := 18481) (by norm_num) (step_9241 hpp hp2 hd) hwp (by simp only [b2_9241]; norm_num)
    · exact False.elim (hne (betaP2_eq_default hmem))
  exact run_peeled_kill he hm hP E (betaP2 b103 b13 b7 b61 b31) hBd h4β
    (betaP2 b103 b13 b7 b61 b31 3) b7 b31 w127 (betaP2 b103 b13 b7 b61 b31 67)
    w271 (betaP2 b103 b13 b7 b61 b31 1087) w577 (betaP2 b103 b13 b7 b61 b31 2311)
    ⟨by simp only [b2_3]; norm_num, fun _ => rfl⟩
    ⟨by linarith [h7_bd.1], fun _ => rfl⟩
    ⟨by linarith [h31_bd.1], fun _ => rfl⟩
    ⟨by rw [hw127]; by_cases h : no127 <;> simp only [if_pos, h] <;> norm_num,
     fun h127P => by have hn : ¬ no127 := fun h => hno127 h h127P; simp only [b2_127]; rw [hw127, if_neg hn]⟩
    ⟨by simp only [b2_67]; norm_num, fun _ => rfl⟩
    ⟨by rw [hw271]; by_cases h : no271 <;> simp only [if_pos, h] <;> norm_num,
     fun h271P => by have hn : ¬ no271 := fun h => hno271 h h271P; simp only [b2_271]; rw [hw271, if_neg hn]⟩
    ⟨by simp only [b2_1087]; norm_num, fun _ => rfl⟩
    ⟨by rw [hw577]; by_cases h : no577 <;> simp only [if_pos, h] <;> norm_num,
     fun h577P => by have hn : ¬ no577 := fun h => hno577 h h577P; simp only [b2_577]; rw [hw577, if_neg hn]⟩
    ⟨by simp only [b2_2311]; norm_num, fun _ => rfl⟩
    hnum

-- Section 7. 2-adic budget lower bounds and Branch 1 exact abundancy contradiction.

private lemma two_pow_dvd_of_subset {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (hT : T ⊆ n.primeFactors)
    (hdvd : 2 ^ k ∣ ∏ p ∈ T, (1 + p ^ n.factorization p)) :
    k ≤ padicValNat 2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod : (∏ p ∈ T, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset T n.primeFactors (fun p => 1 + p ^ n.factorization p) hT
  have h2k : 2 ^ k ∣ 2 * n := hdvd.trans hprod
  have hv := (padicValNat_dvd_iff_le (mul_ne_zero (by norm_num) hn.2.ne')).mp h2k
  rw [padicValNat.mul (by norm_num) hn.2.ne', padicValNat.self (by norm_num)] at hv
  omega

private lemma odd_prime_dvd_one_add_17_pow {e : ℕ} (he : 1 ≤ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + 17 ^ e := by
  have hmod4 : (1 + 17 ^ e) % 4 = 2 := by
    have h17 : 17 ^ e % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have hgt2 : 2 < 1 + 17 ^ e := by
    have : 17 ≤ 17 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
    omega
  set q := (1 + 17 ^ e) / 2
  have hq_odd : q % 2 = 1 := by omega
  have hq_ne1 : q ≠ 1 := by omega
  refine ⟨q.minFac, Nat.minFac_prime hq_ne1, ?_, ?_⟩
  · intro h2
    have h2dvd : 2 ∣ q := h2 ▸ Nat.minFac_dvd q
    omega
  · exact (Nat.minFac_dvd q).trans ⟨2, by omega⟩

private lemma not_487_and_541 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * (17 ^ e) * ∏ p ∈ P, p)
    (hT : ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 487, 541} : Finset ℕ) ⊆ P) : False := by
  let T : Finset ℕ := {3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 487, 541}
  have hprod_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hEqQ : ((2 : ℚ) ^ m + 1) * (1 + (17 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 * (2 : ℚ) ^ m * (17 : ℚ) ^ e * ∏ p ∈ P, (p : ℚ) := by
    have hcast : (((2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) : ℕ) : ℚ) =
        (((2 ^ (m + 1) * (17 ^ e) * ∏ p ∈ P, p : ℕ) : ℚ)) := by exact_mod_cast E
    push_cast at hcast
    rw [pow_succ'] at hcast
    linarith
  have hP_lt2 : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
    rw [Finset.prod_div_distrib, div_lt_iff₀ hprod_pos]
    have h1 : (2 : ℚ) ^ m * (17 : ℚ) ^ e < ((2 : ℚ) ^ m + 1) * (1 + (17 : ℚ) ^ e) := by
      have h2p : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      have h17p : (0 : ℚ) < (17 : ℚ) ^ e := by positivity
      nlinarith
    have hP_pos : (0 : ℚ) < ∏ p ∈ P, ((p : ℚ) + 1) :=
      prod_pos fun p hp => by
        have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
        linarith
    have h2 : (2 : ℚ) ^ m * (17 : ℚ) ^ e * ∏ p ∈ P, ((p : ℚ) + 1) <
        ((2 : ℚ) ^ m + 1) * (1 + (17 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) :=
      mul_lt_mul_of_pos_right h1 hP_pos
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ m * (17 : ℚ) ^ e := by positivity
    rw [hEqQ] at h2
    have h3 : (2 : ℚ) ^ m * (17 : ℚ) ^ e * (∏ p ∈ P, ((p : ℚ) + 1)) <
        (2 : ℚ) ^ m * (17 : ℚ) ^ e * (2 * ∏ p ∈ P, (p : ℚ)) := by linarith
    exact lt_of_mul_lt_mul_left h3 hpow_pos.le
  have hT_le : ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) :=
    prod_subset_one_le hT
      (fun p hp => by
        have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p (hT hp)).1.pos
        exact div_nonneg (by linarith) hp0.le)
      (fun p hp => by
        have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
        rw [le_div_iff₀ hp0]; linarith)
  have hT_gt2 : (2 : ℚ) < ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) := by
    simp only [T,
      prod_insert (by decide : (3 : ℕ) ∉ ({7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (7 : ℕ) ∉ ({11, 13, 31, 43, 61, 67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (11 : ℕ) ∉ ({13, 31, 43, 61, 67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (13 : ℕ) ∉ ({31, 43, 61, 67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (31 : ℕ) ∉ ({43, 61, 67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (43 : ℕ) ∉ ({61, 67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (61 : ℕ) ∉ ({67, 103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (67 : ℕ) ∉ ({103, 127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (103 : ℕ) ∉ ({127, 271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (127 : ℕ) ∉ ({271, 487, 541} : Finset ℕ)),
      prod_insert (by decide : (271 : ℕ) ∉ ({487, 541} : Finset ℕ)),
      prod_pair (by decide : (487 : ℕ) ≠ 541)]
    norm_num
  linarith

private lemma padic_boost_20 {a : ℕ} (h8 : a % 8 = 4) (h : 17 ≤ a + 1) : 20 ≤ a := by omega
private lemma padic_boost_28 {a : ℕ} (h8 : a % 8 = 4) (h : 22 ≤ a + 1) : 28 ≤ a := by omega
private lemma padic_boost_36 {a : ℕ} (h8 : a % 8 = 4) (h : 30 ≤ a + 1) : 36 ≤ a := by omega
private lemma gt127_of_mod_196608 {r : ℕ} (h1 : r ≠ 1) (hm : r % 196608 = 1) : 127 < r := by omega
private lemma not_mem_core127 {r : ℕ} (hr : 127 < r) :
    r ∉ ({3, 7, 11, 13, 17, 31, 43, 61, 67, 103, 127} : Finset ℕ) := by
  simp only [mem_insert, mem_singleton]; omega
private lemma dvd_three_of_mod_two {p : ℕ} (h : p % 3 = 2) : 3 ∣ p + 1 := by omega
private lemma mod_three_one_of_ne {p : ℕ} (h0 : p % 3 ≠ 0) (h2 : p % 3 ≠ 2) : p % 3 = 1 := by omega

-- Section 8. Target hypotheses and main reduction theorem.

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 → padicValNat 2 n % 8 = 4 → 36 ≤ padicValNat 2 n → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 17 → p ≠ 103 → ¬ 13 ∣ p + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 11 → p ≠ 17 → p % 3 = 1) →
    ¬ (487 ∣ n ∧ 541 ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 → padicValNat 2 n % 8 = 4 → 36 ≤ padicValNat 2 n → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 577} : Finset ℕ), p ∣ n) →
    ¬ 271 ∣ n → (487 ∣ n ∨ 823 ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 17 → p ≠ 103 → ¬ 13 ∣ p + 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 11 → p ≠ 17 → p % 3 = 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n hn h17 he4 ha8 hn5 hcore he32k h196 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h17n, hsimple⟩ := simple_of_unique_repeated hn0 h17
  have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, hn0⟩
  have he_pos : 1 ≤ n.factorization 17 :=
    ((show Nat.Prime 17 by norm_num).dvd_iff_one_le_factorization hn0).mp h17n
  have he32k_le : 32768 ≤ n.factorization 17 := Nat.le_of_dvd he_pos he32k
  have he8 : 8 ≤ n.factorization 17 := le_trans (by norm_num) he32k_le
  have hmem_pf : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ n.primeFactors :=
    fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩
  have hsimple_eq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → n.factorization p = 1 :=
    fun p hp h2 hne17 hd => hsimple p (hmem_pf p hp hd) h2 hne17
  have h3n : 3 ∣ n := hcore 3 (by decide)
  have h7n : 7 ∣ n := hcore 7 (by decide)
  have h11n : 11 ∣ n := hcore 11 (by decide)
  have h13n : 13 ∣ n := hcore 13 (by decide)
  have h31n : 31 ∣ n := hcore 31 (by decide)
  have h43n : 43 ∣ n := hcore 43 (by decide)
  have h61n : 61 ∣ n := hcore 61 (by decide)
  have h2_17 : 2 ∣ 1 + 17 ^ n.factorization 17 := by
    have hmod : (1 + 17 ^ n.factorization 17) % 2 = 0 := by
      rw [Nat.add_mod, Nat.pow_mod]; norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  have hm20 : 20 ≤ padicValNat 2 n := by
    let T0 : Finset ℕ := {3, 7, 11, 13, 17, 31, 43, 61}
    have hT0 : T0 ⊆ n.primeFactors := by
      intro x hx
      simp only [T0, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_pf 3 (by norm_num) h3n
      · exact hmem_pf 7 (by norm_num) h7n
      · exact hmem_pf 11 (by norm_num) h11n
      · exact hmem_pf 13 (by norm_num) h13n
      · exact h17pf
      · exact hmem_pf 31 (by norm_num) h31n
      · exact hmem_pf 43 (by norm_num) h43n
      · exact hmem_pf 61 (by norm_num) h61n
    have hd17 : 2 ^ 17 ∣ ∏ p ∈ T0, (1 + p ^ n.factorization p) := by
      have hf3 := hsimple_eq 3 (by norm_num) (by norm_num) (by norm_num) h3n
      have hf7 := hsimple_eq 7 (by norm_num) (by norm_num) (by norm_num) h7n
      have hf11 := hsimple_eq 11 (by norm_num) (by norm_num) (by norm_num) h11n
      have hf13 := hsimple_eq 13 (by norm_num) (by norm_num) (by norm_num) h13n
      have hf31 := hsimple_eq 31 (by norm_num) (by norm_num) (by norm_num) h31n
      have hf43 := hsimple_eq 43 (by norm_num) (by norm_num) (by norm_num) h43n
      have hf61 := hsimple_eq 61 (by norm_num) (by norm_num) (by norm_num) h61n
      simp only [T0, prod_insert (by decide : (3 : ℕ) ∉ ({7, 11, 13, 17, 31, 43, 61} : Finset ℕ)),
        prod_insert (by decide : (7 : ℕ) ∉ ({11, 13, 17, 31, 43, 61} : Finset ℕ)),
        prod_insert (by decide : (11 : ℕ) ∉ ({13, 17, 31, 43, 61} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({17, 31, 43, 61} : Finset ℕ)),
        prod_insert (by decide : (17 : ℕ) ∉ ({31, 43, 61} : Finset ℕ)),
        prod_insert (by decide : (31 : ℕ) ∉ ({43, 61} : Finset ℕ)),
        prod_pair (by decide : (43 : ℕ) ≠ 61),
        hf3, hf7, hf11, hf13, hf31, hf43, hf61, pow_one]
      obtain ⟨k17, hk17⟩ := h2_17
      rw [hk17]
      exact ⟨3 * 7 * 11 * 31 * k17, by ring⟩
    exact padic_boost_20 ha8 (two_pow_dvd_of_subset hn T0 hT0 hd17)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17pf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have hmem_P : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → (q ∈ P ↔ q ∣ n) := by
    intro q hq hq2 hq17
    simp only [P, mem_filter, mem_erase, Nat.mem_primeFactors, mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨hq2, hq, hd, hn0⟩, hq17⟩⟩
  have h5P : 5 ∉ P := fun h => hn5 ((hmem_P 5 Nat.prime_five (by norm_num) (by norm_num)).mp h)
  have h11P : 11 ∈ P := (hmem_P 11 (by norm_num) (by norm_num) (by norm_num)).mpr h11n
  have h13P : 13 ∈ P := (hmem_P 13 (by norm_num) (by norm_num) (by norm_num)).mpr h13n
  have h43P : 43 ∈ P := (hmem_P 43 (by norm_num) (by norm_num) (by norm_num)).mpr h43n
  have h61P : 61 ∈ P := (hmem_P 61 (by norm_num) (by norm_num) (by norm_num)).mpr h61n
  obtain ⟨h67P, h103P⟩ := force_67_103 he8 hm20 hP h5P h11P h13P h43P h61P E
  have h67n : 67 ∣ n := (hmem_P 67 (by norm_num) (by norm_num) (by norm_num)).mp h67P
  have h103n : 103 ∣ n := (hmem_P 103 (by norm_num) (by norm_num) (by norm_num)).mp h103P
  have hm28 : 28 ≤ padicValNat 2 n := by
    let T1 : Finset ℕ := {3, 7, 11, 13, 17, 31, 43, 61, 67, 103}
    have hT1 : T1 ⊆ n.primeFactors := by
      intro x hx
      simp only [T1, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_pf 3 (by norm_num) h3n
      · exact hmem_pf 7 (by norm_num) h7n
      · exact hmem_pf 11 (by norm_num) h11n
      · exact hmem_pf 13 (by norm_num) h13n
      · exact h17pf
      · exact hmem_pf 31 (by norm_num) h31n
      · exact hmem_pf 43 (by norm_num) h43n
      · exact hmem_pf 61 (by norm_num) h61n
      · exact hmem_pf 67 (by norm_num) h67n
      · exact hmem_pf 103 (by norm_num) h103n
    have hd22 : 2 ^ 22 ∣ ∏ p ∈ T1, (1 + p ^ n.factorization p) := by
      have hf3 := hsimple_eq 3 (by norm_num) (by norm_num) (by norm_num) h3n
      have hf7 := hsimple_eq 7 (by norm_num) (by norm_num) (by norm_num) h7n
      have hf11 := hsimple_eq 11 (by norm_num) (by norm_num) (by norm_num) h11n
      have hf13 := hsimple_eq 13 (by norm_num) (by norm_num) (by norm_num) h13n
      have hf31 := hsimple_eq 31 (by norm_num) (by norm_num) (by norm_num) h31n
      have hf43 := hsimple_eq 43 (by norm_num) (by norm_num) (by norm_num) h43n
      have hf61 := hsimple_eq 61 (by norm_num) (by norm_num) (by norm_num) h61n
      have hf67 := hsimple_eq 67 (by norm_num) (by norm_num) (by norm_num) h67n
      have hf103 := hsimple_eq 103 (by norm_num) (by norm_num) (by norm_num) h103n
      simp only [T1, prod_insert (by decide : (3 : ℕ) ∉ ({7, 11, 13, 17, 31, 43, 61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (7 : ℕ) ∉ ({11, 13, 17, 31, 43, 61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (11 : ℕ) ∉ ({13, 17, 31, 43, 61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({17, 31, 43, 61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (17 : ℕ) ∉ ({31, 43, 61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (31 : ℕ) ∉ ({43, 61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (43 : ℕ) ∉ ({61, 67, 103} : Finset ℕ)),
        prod_insert (by decide : (61 : ℕ) ∉ ({67, 103} : Finset ℕ)),
        prod_pair (by decide : (67 : ℕ) ≠ 103),
        hf3, hf7, hf11, hf13, hf31, hf43, hf61, hf67, hf103, pow_one]
      obtain ⟨k17, hk17⟩ := h2_17
      rw [hk17]
      exact ⟨3 * 7 * 11 * 31 * 17 * 13 * k17, by ring⟩
    exact padic_boost_28 ha8 (two_pow_dvd_of_subset hn T1 hT1 hd22)
  have h127P : 127 ∈ P := by
    by_contra h127n
    exact force_p2_core he8 hm28 hP h5P h11P h13P h43P h61P h103P E
      True False False False False
      (fun _ => h127n) False.elim False.elim False.elim False.elim
      ((104 / 103) * ((824 / 823) * (27982 / 27980)))
      ((14 / 13) * ((104 / 103) * ((824 / 823) * (27982 / 27980))))
      ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (27982 / 27980)))))
      ((62 / 61) * ((488 / 487) * (15584 / 15582)))
      ((32 / 31) * ((62 / 61) * ((488 / 487) * (15584 / 15582))))
      1
      ((272 / 271) * ((542 / 541) * ((4328 / 4327) * (147118 / 147116))))
      ((578 / 577) * ((1154 / 1153) * (39202 / 39200)))
      (by simp) rfl rfl (by simp) rfl (by simp) (by simp) (by simp)
      (by simp only [b2_3, b2_67, b2_1087, b2_2311]; norm_num)
  have h127n : 127 ∣ n := (hmem_P 127 (by norm_num) (by norm_num) (by norm_num)).mp h127P
  have hm36 : 36 ≤ padicValNat 2 n := by
    obtain ⟨r, hrp, hr2, hrdvd⟩ := odd_prime_dvd_one_add_17_pow he_pos
    have hrn : r ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1.source_dvd
      hn h17pf hrp hr2 hrdvd
    have hr196 : r % 196608 = 1 := h196 r hrp hr2 hrdvd
    have hr_gt127 : 127 < r := gt127_of_mod_196608 hrp.ne_one hr196
    let T2 : Finset ℕ := insert r {3, 7, 11, 13, 17, 31, 43, 61, 67, 103, 127}
    have hr_not_in : r ∉ ({3, 7, 11, 13, 17, 31, 43, 61, 67, 103, 127} : Finset ℕ) := not_mem_core127 hr_gt127
    have hT2 : T2 ⊆ n.primeFactors := by
      intro x hx
      simp only [T2, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_pf x hrp hrn
      · exact hmem_pf 3 (by norm_num) h3n
      · exact hmem_pf 7 (by norm_num) h7n
      · exact hmem_pf 11 (by norm_num) h11n
      · exact hmem_pf 13 (by norm_num) h13n
      · exact h17pf
      · exact hmem_pf 31 (by norm_num) h31n
      · exact hmem_pf 43 (by norm_num) h43n
      · exact hmem_pf 61 (by norm_num) h61n
      · exact hmem_pf 67 (by norm_num) h67n
      · exact hmem_pf 103 (by norm_num) h103n
      · exact hmem_pf 127 (by norm_num) h127n
    have hd30 : 2 ^ 30 ∣ ∏ p ∈ T2, (1 + p ^ n.factorization p) := by
      have hf3 := hsimple_eq 3 (by norm_num) (by norm_num) (by norm_num) h3n
      have hf7 := hsimple_eq 7 (by norm_num) (by norm_num) (by norm_num) h7n
      have hf11 := hsimple_eq 11 (by norm_num) (by norm_num) (by norm_num) h11n
      have hf13 := hsimple_eq 13 (by norm_num) (by norm_num) (by norm_num) h13n
      have hf31 := hsimple_eq 31 (by norm_num) (by norm_num) (by norm_num) h31n
      have hf43 := hsimple_eq 43 (by norm_num) (by norm_num) (by norm_num) h43n
      have hf61 := hsimple_eq 61 (by norm_num) (by norm_num) (by norm_num) h61n
      have hf67 := hsimple_eq 67 (by norm_num) (by norm_num) (by norm_num) h67n
      have hf103 := hsimple_eq 103 (by norm_num) (by norm_num) (by norm_num) h103n
      have hf127 := hsimple_eq 127 (by norm_num) (by norm_num) (by norm_num) h127n
      have h2r : 2 ∣ 1 + r ^ n.factorization r := by
        obtain ⟨u, hu⟩ := (hrp.odd_of_ne_two hr2).pow (n := n.factorization r)
        exact ⟨u + 1, by linarith⟩
      simp only [T2, prod_insert hr_not_in,
        prod_insert (by decide : (3 : ℕ) ∉ ({7, 11, 13, 17, 31, 43, 61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (7 : ℕ) ∉ ({11, 13, 17, 31, 43, 61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (11 : ℕ) ∉ ({13, 17, 31, 43, 61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (13 : ℕ) ∉ ({17, 31, 43, 61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (17 : ℕ) ∉ ({31, 43, 61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (31 : ℕ) ∉ ({43, 61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (43 : ℕ) ∉ ({61, 67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (61 : ℕ) ∉ ({67, 103, 127} : Finset ℕ)),
        prod_insert (by decide : (67 : ℕ) ∉ ({103, 127} : Finset ℕ)),
        prod_pair (by decide : (103 : ℕ) ≠ 127),
        hf3, hf7, hf11, hf13, hf31, hf43, hf61, hf67, hf103, hf127, pow_one]
      obtain ⟨kr, hkr⟩ := h2r
      obtain ⟨k17, hk17⟩ := h2_17
      rw [hkr, hk17]
      exact ⟨3 * 7 * 11 * 31 * 17 * 13 * kr * k17, by ring⟩
    exact padic_boost_36 ha8 (two_pow_dvd_of_subset hn T2 hT2 hd30)
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨_, _, hF3, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h13_lock : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 17 → p ≠ 103 → ¬ 13 ∣ p + 1 := by
    intro p hpf hp2 hp17 hp103 hd
    have hpP : p ∈ P := (hmem_P p (Nat.prime_of_mem_primeFactors hpf) hp2 hp17).mpr
      (Nat.dvd_of_mem_primeFactors hpf)
    exact hp103 (hF3 13 (by norm_num) (by norm_num) (by decide) p hpP 103 h103P hd (by decide))
  have hmod3_lock : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 11 → p ≠ 17 → p % 3 = 1 := by
    intro p hpf hp2 hp3 hp11 hp17
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpP : p ∈ P := (hmem_P p hpp hp2 hp17).mpr (Nat.dvd_of_mem_primeFactors hpf)
    have hne0 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne2 : p % 3 ≠ 2 := fun h2 =>
      hp11 (hF3 3 Nat.prime_three (by norm_num) (by decide) p hpP 11 h11P (dvd_three_of_mod_two h2) (by decide))
    exact mod_three_one_of_ne hne0 hne2
  by_cases h271n : 271 ∣ n
  · have h271P : 271 ∈ P := (hmem_P 271 (by norm_num) (by norm_num) (by norm_num)).mpr h271n
    have hno487_541 : ¬ (487 ∣ n ∧ 541 ∣ n) := by
      rintro ⟨h487n, h541n⟩
      have h3P : 3 ∈ P := (hmem_P 3 (by norm_num) (by norm_num) (by norm_num)).mpr h3n
      have h7P : 7 ∈ P := (hmem_P 7 (by norm_num) (by norm_num) (by norm_num)).mpr h7n
      have h31P : 31 ∈ P := (hmem_P 31 (by norm_num) (by norm_num) (by norm_num)).mpr h31n
      have h487P : 487 ∈ P := (hmem_P 487 (by norm_num) (by norm_num) (by norm_num)).mpr h487n
      have h541P : 541 ∈ P := (hmem_P 541 (by norm_num) (by norm_num) (by norm_num)).mpr h541n
      apply not_487_and_541 hP E
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    have hdiv1 : ∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271} : Finset ℕ), p ∣ n := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    exact (hA1 n hn h17 he4 ha8 hm36 hn5 hdiv1 he32k h196 h13_lock hmod3_lock hno487_541).trans
      (le_max_left A1 A2)
  · have h271nP : 271 ∉ P := fun h => h271n ((hmem_P 271 (by norm_num) (by norm_num) (by norm_num)).mp h)
    have h577P : 577 ∈ P := by
      by_contra h577n
      exact force_p2_core he8 hm36 hP h5P h11P h13P h43P h61P h103P E
        False True True False False
        False.elim (fun _ => h271nP) (fun _ => h577n) False.elim False.elim
        ((104 / 103) * ((824 / 823) * (27982 / 27980)))
        ((14 / 13) * ((104 / 103) * ((824 / 823) * (27982 / 27980))))
        ((8 / 7) * ((14 / 13) * ((104 / 103) * ((824 / 823) * (27982 / 27980)))))
        ((62 / 61) * ((488 / 487) * (15584 / 15582)))
        ((32 / 31) * ((62 / 61) * ((488 / 487) * (15584 / 15582))))
        ((128 / 127) * (15494 / 15492))
        1 1
        (by simp) rfl rfl (by simp) rfl (by simp) (by simp) (by simp)
        (by simp only [b2_3, b2_67, b2_1087, b2_2311]; norm_num)
    have h577n : 577 ∣ n := (hmem_P 577 (by norm_num) (by norm_num) (by norm_num)).mp h577P
    have h487_or_823 : 487 ∣ n ∨ 823 ∣ n := by
      by_contra hboth
      push Not at hboth
      have h487nP : 487 ∉ P := fun h => hboth.1 ((hmem_P 487 (by norm_num) (by norm_num) (by norm_num)).mp h)
      have h823nP : 823 ∉ P := fun h => hboth.2 ((hmem_P 823 (by norm_num) (by norm_num) (by norm_num)).mp h)
      exact force_p2_core he8 hm36 hP h5P h11P h13P h43P h61P h103P E
        False True False True True
        False.elim (fun _ => h271nP) False.elim (fun _ => h487nP) (fun _ => h823nP)
        ((104 / 103) * (13184 / 13182))
        ((14 / 13) * ((104 / 103) * (13184 / 13182)))
        ((8 / 7) * ((14 / 13) * ((104 / 103) * (13184 / 13182))))
        ((62 / 61) * ((1952 / 1951) * (15608 / 15606)))
        ((32 / 31) * ((62 / 61) * ((1952 / 1951) * (15608 / 15606))))
        ((128 / 127) * (15494 / 15492))
        1
        ((578 / 577) * ((1154 / 1153) * (39202 / 39200)))
        (by simp) rfl rfl (by simp) rfl (by simp) (by simp) (by simp)
        (by simp only [b2_3, b2_67, b2_1087, b2_2311]; norm_num)
    have hdiv2 : ∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 577} : Finset ℕ), p ∣ n := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    exact (hA2 n hn h17 he4 ha8 hm36 hn5 hdiv2 h271n h487_or_823 he32k h196 h13_lock hmod3_lock).trans
      (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R2
