import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

/-!
# Cyclotomic Prime-Divisor Sieve and `2`-Adic Valuation Separation at `c = 3 ^ 7 * 139 ^ 2`

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H2` (`v_2(a) ∈ {2, 3}` at `c = 3 ^ 7 * 139 ^ 2`)
by unconditionally eliminating `8` new prime divisors `{67, 71, 103, 113, 157, 163, 179, 181}` of `a` at `v_2(a) = 2`
and `8` new prime divisors `{43, 67, 89, 101, 103, 113, 163, 191}` of `a` at `v_2(a) = 3`, then separating the two
disjoint `2`-adic valuation regimes `v_2(a) = 2` (`H1`) and `v_2(a) = 3` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1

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

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (hrd hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem no_sq_lhs {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r * r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : False := by
  have hrP : r ∈ P := force_in_P hpP hnat hr hr2 hrd ((dvd_mul_right r r).trans hd)
  rw [hnat, ← Finset.mul_prod_erase P (fun q => q) hrP, mul_left_comm] at hd
  have h1 : r ∣ 2 ^ (a + 1) * 1565001 * ∏ q ∈ P.erase r, q :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp h1 with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact hrd hc
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hpP q (Finset.mem_of_mem_erase hq)).1).mp hrq
    exact (Finset.ne_of_mem_erase hq) heq.symm

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem no_sq_shift {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r * r ∣ q + 1) : False :=
  no_sq_lhs hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)


private theorem two_pow_four_p_dvd {a p : ℕ} (hp_odd : Odd p)
    (hv2 : a.factorization 2 = 2) (hp_dvd : p ∣ a) : 2 ^ (4 * p) + 1 ∣ 2 ^ a + 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hv2
  set m := ordCompl[2] a
  have hord : 4 * m = a := by
    have h := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * m = a at h
    rw [hv2] at h
    simpa using h
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have hnot2 := Nat.not_dvd_ordCompl Nat.prime_two ha0
    omega)
  have hcop : Nat.Coprime p 4 := hp_odd.coprime_two_right.pow_right 2
  have hpm : p ∣ m := hcop.dvd_of_dvd_mul_left (show p ∣ 4 * m by rwa [hord])
  obtain ⟨r, hr⟩ := hpm
  have hr_odd : Odd r := by
    rw [hr] at hm_odd
    exact Odd.of_dvd_nat hm_odd ⟨p, mul_comm p r⟩
  have ha_eq : a = (4 * p) * r := by
    calc a = 4 * m := hord.symm
      _ = 4 * (p * r) := by rw [hr]
      _ = (4 * p) * r := by ring
  rw [ha_eq, pow_mul 2 (4 * p) r]
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (4 * p)) 1 (n := r) hr_odd
  rwa [one_pow] at hd

private theorem two_pow_eight_p_dvd {a p : ℕ} (hp_odd : Odd p)
    (hv2 : a.factorization 2 = 3) (hp_dvd : p ∣ a) : 2 ^ (8 * p) + 1 ∣ 2 ^ a + 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hv2
  set m := ordCompl[2] a
  have hord : 8 * m = a := by
    have h := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * m = a at h
    rw [hv2] at h
    simpa using h
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have hnot2 := Nat.not_dvd_ordCompl Nat.prime_two ha0
    omega)
  have hcop : Nat.Coprime p 8 := hp_odd.coprime_two_right.pow_right 3
  have hpm : p ∣ m := hcop.dvd_of_dvd_mul_left (show p ∣ 8 * m by rwa [hord])
  obtain ⟨r, hr⟩ := hpm
  have hr_odd : Odd r := by
    rw [hr] at hm_odd
    exact Odd.of_dvd_nat hm_odd ⟨p, mul_comm p r⟩
  have ha_eq : a = (8 * p) * r := by
    calc a = 8 * m := hord.symm
      _ = 8 * (p * r) := by rw [hr]
      _ = (8 * p) * r := by ring
  rw [ha_eq, pow_mul 2 (8 * p) r]
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (8 * p)) 1 (n := r) hr_odd
  rwa [one_pow] at hd

private theorem v2_eq_2_sieve_new {a : ℕ} {P : Finset ℕ}
    (hv2 : a.factorization 2 = 2)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    ∀ p ∈ ({67, 71, 103, 113, 157, 163, 179, 181} : Finset ℕ), ¬ p ∣ a := by
  intro p hp_in hp_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
  rcases hp_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : 75041 ∣ 2 ^ (4 * 67) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 75041 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 379 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 2273 ∣ 2 ^ (4 * 71) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 2273 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 379 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 454849 ∣ 2 ^ (4 * 103) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 454849 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    exact no_sq_shift hpP hnat c0 (r := 5) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · have h0 : 9041 ∣ 2 ^ (4 * 113) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 9041 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 137 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 137 c1 (by decide)
  · have h0 : 7537 ∣ 2 ^ (4 * 157) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 7537 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 3769 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 2609 ∣ 2 ^ (4 * 163) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 2609 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 94513 ∣ 2 ^ (4 * 179) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 94513 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 157 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 79 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c3 (by decide)
  · have h0 : 2897 ∣ 2 ^ (4 * 181) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 2897 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_four_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 23 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 23 c1 (by decide)

private theorem v2_eq_3_sieve_new {a : ℕ} {P : Finset ℕ}
    (hv2 : a.factorization 2 = 3)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    ∀ p ∈ ({43, 67, 89, 101, 103, 113, 163, 191} : Finset ℕ), ¬ p ∣ a := by
  intro p hp_in hp_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
  rcases hp_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : 4129 ∣ 2 ^ (8 * 43) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 4129 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 4289 ∣ 2 ^ (8 * 67) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 4289 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 290497 ∣ 2 ^ (8 * 89) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 290497 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 11173 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 151 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 151 c2 (by decide)
  · have h0 : 203617 ∣ 2 ^ (8 * 101) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 203617 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 1669 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 19777 ∣ 2 ^ (8 * 103) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 19777 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 29 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 65089 ∣ 2 ^ (8 * 113) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 65089 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 41729 ∣ 2 ^ (8 * 163) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 41729 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 6113 ∣ 2 ^ (8 * 191) + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 6113 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0.trans (two_pow_eight_p_dvd (by decide) hv2 hp_dvd))
    have c1 : 1019 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)

/-- Surviving `v_2(a) = 2` binary exponents (`92 ≤ a`) with `18` excluded odd prime divisors. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a.factorization 2 = 2 ∧ 92 ≤ a ∧
    (∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59, 67, 71, 103, 113, 157, 163, 179, 181} : Finset ℕ), ¬ p ∣ a) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving `v_2(a) = 3` binary exponents (`40 ≤ a`) with `14` excluded odd prime divisors. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a.factorization 2 = 3 ∧ 40 ≤ a ∧
    (∀ p ∈ ({3, 7, 11, 17, 29, 31, 43, 67, 89, 101, 103, 113, 163, 191} : Finset ℕ), ¬ p ∣ a) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨hbranch, S, hScard, hSsub, hpS, E⟩
  have ha_pos : 0 < a := by rcases hbranch with ⟨_, ha92, _⟩ | ⟨_, ha40, _⟩ <;> omega
  obtain ⟨hpr, hout, heq⟩ := Core42255027.balance_of_test ha_pos hpS E
  have hp_core : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := fun q h => by
    have hh := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact ⟨(hpr q h).1, (hpr q h).2, hh⟩
  obtain ⟨_, _, hrest, hnat, _, _⟩ := Core3139Seed.residual ha_pos hp_core heq
  set P := S \ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hrest q h).1, (hrest q h).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ) := fun q h => by
    obtain ⟨_, _, h3', h139', hF⟩ := hrest q h
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3' rfl
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
    · exact h139' rfl
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
  rcases hbranch with ⟨hv2, ha92, hold⟩ | ⟨hv3, ha40, hold⟩
  · have hnew := v2_eq_2_sieve_new hv2 hpP hinel hnat
    refine Or.inl ⟨hv2, ha92, ?_, S, hScard, hSsub, hpS, E⟩
    intro p hp_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    rcases hp_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hold 3 (by decide)
    · exact hold 5 (by decide)
    · exact hold 7 (by decide)
    · exact hold 11 (by decide)
    · exact hold 13 (by decide)
    · exact hold 17 (by decide)
    · exact hold 19 (by decide)
    · exact hold 29 (by decide)
    · exact hold 31 (by decide)
    · exact hold 59 (by decide)
    · exact hnew 67 (by decide)
    · exact hnew 71 (by decide)
    · exact hnew 103 (by decide)
    · exact hnew 113 (by decide)
    · exact hnew 157 (by decide)
    · exact hnew 163 (by decide)
    · exact hnew 179 (by decide)
    · exact hnew 181 (by decide)
  · have hnew := v2_eq_3_sieve_new hv3 hpP hinel hnat
    refine Or.inr ⟨hv3, ha40, ?_, S, hScard, hSsub, hpS, E⟩
    intro p hp_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    rcases hp_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hold 3 (by decide)
    · exact hold 7 (by decide)
    · exact hold 11 (by decide)
    · exact hold 17 (by decide)
    · exact hold 29 (by decide)
    · exact hold 31 (by decide)
    · exact hnew 43 (by decide)
    · exact hnew 67 (by decide)
    · exact hnew 89 (by decide)
    · exact hnew 101 (by decide)
    · exact hnew 103 (by decide)
    · exact hnew 113 (by decide)
    · exact hnew 163 (by decide)
    · exact hnew 191 (by decide)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1
