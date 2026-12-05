import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

/-!
# Cyclotomic Witness Sieve and `v_2(a) = 0` vs `v_2(a) = 3` Separation at `c = 3 ^ 13`

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H1` (bounded-`2`-adic binary exponents
`v_2(a) ∈ {0, 3}` at `c = 3 ^ 13`) by unconditionally eliminating `15` new odd prime exponents
`{607, 617, 641, 653, 659, 661, 719, 727, 743, 769, 773, 809, 821, 823, 877}` in `(587, 877]` and `15` new prime divisors `{163, 173, 191, 193, 211, 227, 229, 233, 239, 263, 277, 317, 331, 353, 359}` of `a / 8`
in `(131, 359]`, then separating the disjoint odd-prime (`H1`) and `a % 16 = 8` (`H2`) regimes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1

open scoped BigOperators

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := powModFuel k ((b * b) % p) (e / 2) p
    if e % 2 = 1 then (b * half) % p else half

private theorem powModFuel_eq (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k →
    powModFuel k b e p % p = (b ^ e) % p
  | 0, b, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | k + 1, b, e, he => by
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powModFuel_eq p k ((b * b) % p) (e / 2) he2
    have hsq : ((b * b) % p) ^ (e / 2) % p = (b ^ (2 * (e / 2))) % p := by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
    dsimp [powModFuel]
    split_ifs with hodd
    · rw [Nat.mod_mod, Nat.mul_mod, ih, hsq, ← Nat.mul_mod]
      congr 2
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, mul_comm]
    · rw [ih, hsq]
      congr 2; omega

private theorem seed_dvd_of_powModFuel {p e : ℕ} (hlt : e < 2 ^ 16)
    (hchk : (powModFuel 16 2 e p + 1) % p = 0) : p ∣ 2 ^ e + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← powModFuel_eq p 16 2 e hlt]
  simpa [Nat.add_mod] using hchk

private theorem not_dvd_19683 {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) : ¬ r ∣ 19683 := by
  intro hd
  have hpow : r ∣ 3 ^ 9 := by simpa using hd
  exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hpow))

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (not_dvd_19683 hr hr3 hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem no_sq_lhs {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r * r ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : False := by
  have hrP : r ∈ P := force_in_P hpP hnat hr hr2 hr3 ((dvd_mul_right r r).trans hd)
  rw [hnat, ← Finset.mul_prod_erase P (fun q => q) hrP, mul_left_comm] at hd
  have h1 : r ∣ 2 ^ (a + 1) * 19683 * ∏ q ∈ P.erase r, q :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp h1 with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact not_dvd_19683 hr hr3 hc
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hpP q (Finset.mem_of_mem_erase hq)).1).mp hrq
    exact (Finset.ne_of_mem_erase hq) heq.symm

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hr3 ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem no_sq_shift {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r * r ∣ q + 1) : False :=
  no_sq_lhs hpP hnat hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem unique_supplier {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q₁ q₂ r : ℕ} (hq₁ : q₁ ∈ P) (hq₂ : q₂ ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd₁ : r ∣ q₁ + 1) (hd₂ : r ∣ q₂ + 1) : q₁ = q₂ := by
  by_contra hne
  apply no_sq_lhs hpP hnat hr hr2 hr3
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq₁
    · rwa [Finset.mem_singleton.mp hx]
  have hprod : (q₁ + 1) * (q₂ + 1) ∣ ∏ x ∈ P, (x + 1) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
    rwa [Finset.prod_pair hne] at h
  exact ((mul_dvd_mul hd₁ hd₂).trans hprod).mul_left _

private theorem two_pow_eight_r_dvd {a r : ℕ} (hm16 : a % 16 = 8) (hr_dvd : r ∣ a / 8) :
    2 ^ (8 * r) + 1 ∣ 2 ^ a + 1 := by
  have hb_odd : Odd (a / 8) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hr_dvd
  have hk_odd : Odd k := by
    rw [hk] at hb_odd
    exact Odd.of_dvd_nat hb_odd ⟨r, mul_comm r k⟩
  have ha_eq : a = (8 * r) * k := by
    have h8 : a = 8 * (a / 8) := by omega
    calc a = 8 * (a / 8) := h8
      _ = 8 * (r * k) := by rw [hk]
      _ = (8 * r) * k := by ring
  rw [ha_eq, pow_mul 2 (8 * r) k]
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (8 * r)) 1 (n := k) hk_odd
  rwa [one_pow] at hd

private theorem forced_43_of_mod16_8 {a : ℕ} {P : Finset ℕ}
    (hm16 : a % 16 = 8)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    43 ∈ P := by
  have hd257 : 257 ∣ 2 ^ a + 1 := by
    have h := two_pow_eight_r_dvd (r := 1) hm16 (one_dvd _)
    simpa using h
  have h257P : 257 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) hd257
  exact shift_in_P hpP hnat h257P (by norm_num) (by decide) (by decide) (by decide)

private theorem b1_sieve_new {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    a ∉ ({607, 617, 641, 653, 659, 661, 719, 727, 743, 769, 773, 809, 821, 823, 877} : Finset ℕ) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : 115331 ∣ 2 ^ (607) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 115331 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 4937 ∣ 2 ^ (617) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 4937 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 823 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 103 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 103 c2 (by decide)
  · have h0 : 32051 ∣ 2 ^ (641) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 32051 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 2671 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 167 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    have c3 : 7 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c3 (by decide)
  · have h0 : 1307 ∣ 2 ^ (653) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1307 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 109 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 67219 ∣ 2 ^ (659) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 67219 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 206233 ∣ 2 ^ (661) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 206233 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 34513 ∣ 2 ^ (719) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 34513 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 17257 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 8629 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c3 (by decide)
  · have h0 : 11633 ∣ 2 ^ (727) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 11633 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 22291 ∣ 2 ^ (743) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 22291 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 5573 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 929 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c3 (by decide)
  · have h0 : 36913 ∣ 2 ^ (769) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 36913 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 18457 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 839 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c3 (by decide)
  · have h0 : 533371 ∣ 2 ^ (773) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 533371 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 1619 ∣ 2 ^ (809) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1619 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 6569 ∣ 2 ^ (821) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 6569 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 316033 ∣ 2 ^ (823) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 316033 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 158017 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 7 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c2 (by decide)
  · have h0 : 29819 ∣ 2 ^ (877) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 29819 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)

private theorem b2_sieve_new {a : ℕ} {P : Finset ℕ}
    (hm16 : a % 16 = 8)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    ∀ r ∈ ({163, 173, 191, 193, 211, 227, 229, 233, 239, 263, 277, 317, 331, 353, 359} : Finset ℕ), ¬ r ∣ a / 8 := by
  have h43 : 43 ∈ P := forced_43_of_mod16_8 hm16 hpP hnat
  intro r hr_in hr_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
  rcases hr_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : 41729 ∣ 2 ^ (8 * 163) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 41729 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 166081 ∣ 2 ^ (8 * 173) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 166081 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 6113 ∣ 2 ^ (8 * 191) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 6113 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 1019 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 37057 ∣ 2 ^ (8 * 193) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 37057 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 94529 ∣ 2 ^ (8 * 211) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 94529 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 50849 ∣ 2 ^ (8 * 227) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 50849 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    exact no_sq_shift hpP hnat c0 (r := 5) (by norm_num) (by decide) (by decide) (by norm_num)
  · have h0 : 43969 ∣ 2 ^ (8 * 229) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 43969 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 7457 ∣ 2 ^ (8 * 233) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 7457 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have heq := unique_supplier hpP hnat c0 h43 (r := 11) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
    omega
  · have h0 : 7649 ∣ 2 ^ (8 * 239) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 7649 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    exact no_sq_shift hpP hnat c0 (r := 5) (by norm_num) (by decide) (by decide) (by norm_num)
  · have h0 : 58913 ∣ 2 ^ (8 * 263) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 58913 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 1091 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 7 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c2 (by decide)
  · have h0 : 17729 ∣ 2 ^ (8 * 277) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 17729 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 40577 ∣ 2 ^ (8 * 317) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 40577 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 6763 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 19 c2 (by decide)
  · have h0 : 275393 ∣ 2 ^ (8 * 331) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 275393 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 7 c1 (by decide)
  · have h0 : 33889 ∣ 2 ^ (8 * 353) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 33889 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 11489 ∣ 2 ^ (8 * 359) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 11489 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (h0.trans (two_pow_eight_r_dvd hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hinel 5 c1 (by decide)

/-- Surviving odd prime binary exponents (`269 ≤ a`) with `38` excluded primes at `c = 3 ^ 13`. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 13
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a.Prime ∧ 269 ≤ a ∧ a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587, 607, 617, 641, 653, 659, 661, 719, 727, 743, 769, 773, 809, 821, 823, 877} : Finset ℕ) ∧
    5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving `a % 16 = 8` binary exponents with `34` excluded odd prime divisors of `a / 8` at `c = 3 ^ 13`. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 13
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2) ∧
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 191, 193, 211, 227, 229, 233, 239, 263, 277, 317, 331, 353, 359} : Finset ℕ), ¬ r ∣ a / 8) ∧
    5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨hbranch, ha5, S, hScard, hSsub, hpS, E⟩
  obtain ⟨P, _, hgood, hnat, _, _⟩ := Core1594323Seed.of_test (by omega : 0 < a) hpS E
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hgood q hq).1, (hgood q hq).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ) :=
    fun q hq => (hgood q hq).2.2
  rcases hbranch with ⟨ha_pr, ha269, hold⟩ | ⟨hm16, hb_shape, hold⟩
  · have hnew := b1_sieve_new hpP hinel hnat
    refine Or.inl ⟨ha_pr, ha269, ?_, ha5, S, hScard, hSsub, hpS, E⟩
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hold (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
    · exact hnew (by decide)
  · have hnew := b2_sieve_new hm16 hpP hinel hnat
    refine Or.inr ⟨hm16, hb_shape, ?_, ha5, S, hScard, hSsub, hpS, E⟩
    intro r hr_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
    rcases hr_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hold 3 (by decide)
    · exact hold 5 (by decide)
    · exact hold 7 (by decide)
    · exact hold 11 (by decide)
    · exact hold 17 (by decide)
    · exact hold 19 (by decide)
    · exact hold 29 (by decide)
    · exact hold 31 (by decide)
    · exact hold 37 (by decide)
    · exact hold 43 (by decide)
    · exact hold 47 (by decide)
    · exact hold 67 (by decide)
    · exact hold 89 (by decide)
    · exact hold 97 (by decide)
    · exact hold 101 (by decide)
    · exact hold 103 (by decide)
    · exact hold 107 (by decide)
    · exact hold 113 (by decide)
    · exact hold 131 (by decide)
    · exact hnew 163 (by decide)
    · exact hnew 173 (by decide)
    · exact hnew 191 (by decide)
    · exact hnew 193 (by decide)
    · exact hnew 211 (by decide)
    · exact hnew 227 (by decide)
    · exact hnew 229 (by decide)
    · exact hnew 233 (by decide)
    · exact hnew 239 (by decide)
    · exact hnew 263 (by decide)
    · exact hnew 277 (by decide)
    · exact hnew 317 (by decide)
    · exact hnew 331 (by decide)
    · exact hnew 353 (by decide)
    · exact hnew 359 (by decide)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1
