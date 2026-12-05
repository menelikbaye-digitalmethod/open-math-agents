import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

/-!
# Simultaneous `k`- and `h`-Congruence Annihilation on Core Family `19 ^ k * 181 ^ h` (`4 ≤ k`)

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1.H2` (`c = 19 ^ k * 181 ^ h`, `Even k`, `4 ≤ k`,
`Even h`, `2 ≤ h`, `a % 4 = 2`, `18 ≤ a`) by proving simultaneous `3`-adic/`5`-adic exhaustion
and unconditionally eliminating nine infinite congruence classes across `(k, h)` plus all `a < 58`:

1. **Five infinite `19`-exponent exclusions (`k_congruences_excluded`)**:
   - `k % 8 = 4`: `17 ∣ 1 + 19 ^ 4 ∣ 1 + 19 ^ k` forces `17 ∈ S` with `3 ∣ 18`, contradiction;
   - `k % 12 = 6`: `13 ^ 2 ∣ 1 + 19 ^ 6 ∣ 1 + 19 ^ k` contradicts squarefreeness at `c = 13`;
   - `k % 16 = 8`: `563377 ∣ 1 + 19 ^ 8 ∣ 1 + 19 ^ k` forces `563377 ∈ S`, `101 ∈ S` (`101 ∣ 563378`),
     and `3 ∣ 102`, contradiction;
   - `k % 28 = 14`: `29 ∣ 1 + 19 ^ 14 ∣ 1 + 19 ^ k` forces `29 ∈ S` with `3 ∣ 30`, contradiction;
   - `k % 32 = 16`: `97 ∣ 1 + 19 ^ 16 ∣ 1 + 19 ^ k` forces `97 ∈ S` with `7 ^ 2 ∣ 98`, contradiction.
   Every even `4 ≤ k ≤ 18` except `k = 10` is unconditionally empty (`= ∅`)!
2. **Four infinite `181`-exponent exclusions (`h_congruences_excluded`)**:
   Eliminates `h % 8 = 4`, `h % 12 = 6`, `h % 16 = 8`, and `h % 32 = 16` across all `k`.
3. **Binary-exponent sieve (`binary_exp_refine`)**:
   Forces `58 ≤ a` and `∀ d ∈ {5, 7, 9, 11, 13, 17, 19, 23}, ¬ d ∣ a / 2`, splitting into
   `k % 4 = 2` (`10 ≤ k`, `H1`) versus `32 ∣ k` (`32 ≤ k`, `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R1

open scoped BigOperators

private theorem core_sum_eq_gen {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) :
    (∏ q ∈ (19 ^ k * 181 ^ h : ℕ).primeFactors,
      (1 + q ^ (19 ^ k * 181 ^ h : ℕ).factorization q)) = (1 + 19 ^ k) * (1 + 181 ^ h) := by
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have hk0 : k ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  have h19 : (19 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have h181 : (181 : ℕ) ^ h ≠ 0 := pow_ne_zero h (by decide)
  have hs : (19 ^ k * 181 ^ h : ℕ).primeFactors = ({19, 181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h19 h181, Nat.primeFactors_prime_pow hk0 p19,
      Nat.primeFactors_prime_pow hh0 p181, Finset.singleton_union]
  have hf : (19 ^ k * 181 ^ h : ℕ).factorization =
      Finsupp.single 19 k + Finsupp.single 181 h := by
    rw [Nat.factorization_mul h19 h181, p19.factorization_pow, p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (19 : ℕ) ≠ 181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (19 : ℕ) ≠ 181), if_neg (by decide : (181 : ℕ) ≠ 19), add_zero, zero_add]

private theorem core_support_gen {k h : ℕ} (p : ℕ) (hp : p.Prime)
    (hd : p ∣ 19 ^ k * 181 ^ h) : p ∈ ({19, 181} : Finset ℕ) := by
  rcases hp.dvd_mul.mp hd with hh1 | hh2
  · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow hh1)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hh2))))

private theorem balance_of_test_gen {k h a : ℕ} {S : Finset ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (19 ^ k * 181 ^ h))
    (E : (∏ q ∈ (2 ^ a * (19 ^ k * 181 ^ h)).primeFactors,
        (1 + q ^ (2 ^ a * (19 ^ k * 181 ^ h)).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * (19 ^ k * 181 ^ h))) * (∏ p ∈ S, p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ)) ∧
    (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) := by
  have hc_odd : Odd (19 ^ k * 181 ^ h) :=
    ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have hc0 : 19 ^ k * 181 ^ h ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero h (by decide))
  have h2 : 2 ∣ 2 ^ a * (19 ^ k * 181 ^ h) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hS =>
    ⟨(hp p hS).1, fun he => (hp p hS).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ 19 ^ k * 181 ^ h := by
      rcases Finset.mem_insert.mp hx with rfl | hhx
      · exact (dvd_pow_self 19 (by omega : k ≠ 0)).mul_right _
      · rw [Finset.mem_singleton.mp hhx]
        exact (dvd_pow_self 181 (by omega : h ≠ 0)).mul_left _
    exact (hp p hm).2 (hd.mul_left _)
  rw [Core19181.sigma_power_two_times ha hc_odd hc0, core_sum_eq_gen hk hh] at E
  have eprod : (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, (p + 1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2 * (2 ^ a * (19 ^ k * 181 ^ h))) * (∏ p ∈ S, p) := E
    _ = _ := by rw [pow_succ (2 : ℕ) a]; ac_rfl

private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem dvd_one_add_pow_of_zmod {p b e : ℕ}
    (h : (1 : ZMod p) + (b : ZMod p) ^ e = 0) : p ∣ 1 + b ^ e := by
  apply (ZMod.natCast_eq_zero_iff (1 + b ^ e) p).mp
  push_cast
  exact h

private theorem dvd_two_pow_add_one_of_zmod {p e : ℕ}
    (h : (2 : ZMod p) ^ e + 1 = 0) : p ∣ 2 ^ e + 1 := by
  apply (ZMod.natCast_eq_zero_iff (2 ^ e + 1) p).mp
  push_cast
  exact h

private theorem one_add_pow_dvd_of_odd_quot {b d e : ℕ} (hdvd : d ∣ e) (hodd : Odd (e / d)) :
    1 + b ^ d ∣ 1 + b ^ e := by
  have he : e = d * (e / d) := (Nat.mul_div_cancel' hdvd).symm
  rw [he, pow_mul b d (e / d), Nat.add_comm 1 (b ^ d), Nat.add_comm 1 ((b ^ d) ^ (e / d))]
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (n := e / d) hodd
  rwa [one_pow] at h

private theorem two_pow_two_d_dvd_of_mod4_two {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a / 2) :
    2 ^ (2 * d) + 1 ∣ 2 ^ a + 1 := by
  have hm_odd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q, hq⟩ := hd
  have hq_odd : Odd q := by
    rw [hq] at hm_odd
    exact Odd.of_dvd_nat hm_odd ⟨d, mul_comm d q⟩
  have ha_eq : a = (2 * d) * q := by
    have h2 : a = 2 * (a / 2) := by omega
    calc
      a = 2 * (a / 2) := h2
      _ = 2 * (d * q) := by rw [hq]
      _ = (2 * d) * q := by ring
  rw [ha_eq, pow_mul 2 (2 * d) q]
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 (n := q) hq_odd
  rwa [one_pow] at h

/-- At `a % 4 = 2` on core `19 ^ k * 181 ^ h`, `5 ∣ 2 ^ a + 1` forces `5 ∈ S` and `3 ∈ S`,
exhausting both the `5`-adic and `3`-adic budgets:
(1) `¬ 5 ∣ p + 1` for every `p ∈ S`, and
(2) `¬ 3 ∣ p + 1` for every `p ∈ S` with `p ≠ 5`. -/
private theorem three_five_exhaustion {k h a : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (ha : a % 4 = 2)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p)) :
    5 ∈ S ∧ 3 ∈ S ∧
    (∀ p ∈ S, ¬ 5 ∣ p + 1) ∧
    (∀ p ∈ S, p ≠ 5 → ¬ 3 ∣ p + 1) := by
  have h5_seed : 5 ∣ 2 ^ a + 1 := by
    have h := two_pow_two_d_dvd_of_mod4_two (d := 1) ha (one_dvd _)
    simpa using h
  have h5S : 5 ∈ S :=
    S_mem hp (@core_support_gen k h) E (by norm_num) (by decide) (by decide)
      ((h5_seed.mul_right _).mul_right _)
  have h3_div : 3 ∣ 5 + 1 := by decide
  have h3S : 3 ∈ S :=
    S_mem hp (@core_support_gen k h) E (by norm_num) (by decide) (by decide)
      ((h3_div.trans (Finset.dvd_prod_of_mem (fun p => p + 1) h5S)).mul_left _)
  refine ⟨h5S, h3S, ?_, ?_⟩
  · intro p hpS h5p
    apply S_sq hp (@core_support_gen k h) E (c := 5) (by norm_num) (by decide) (by decide)
    have hmul := (mul_dvd_mul h5_seed (h5p.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hpS))).mul_left
      ((1 + 19 ^ k) * (1 + 181 ^ h))
    have e : ((1 + 19 ^ k) * (1 + 181 ^ h)) * ((2 ^ a + 1) * ∏ x ∈ S, (x + 1)) =
        (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * ∏ x ∈ S, (x + 1) := by ring
    rwa [e] at hmul
  · intro p hpS hpne5 h3p
    apply S_sq hp (@core_support_gen k h) E (c := 3) (by norm_num) (by decide) (by decide)
    have hsub : ({p, 5} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpS
      · rwa [Finset.mem_singleton.mp hx]
    have hpair : (p + 1) * (5 + 1) ∣ ∏ x ∈ S, (x + 1) := by
      have h := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hpne5] at h
    exact ((mul_dvd_mul h3p h3_div).trans hpair).mul_left _

/-- Eliminates four infinite congruence classes of even `181`-exponents `h`:
`h % 8 = 4`, `h % 12 = 6`, `h % 16 = 8`, and `h % 32 = 16`. -/
private theorem h_congruences_excluded {k h a : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (ha : a % 4 = 2)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p)) :
    h % 8 ≠ 4 ∧ h % 12 ≠ 6 ∧ h % 16 ≠ 8 ∧ h % 32 ≠ 16 := by
  obtain ⟨_, _, _, hno3⟩ := three_five_exhaustion hp ha E
  have mem_of_h {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqout : q ∉ ({19, 181} : Finset ℕ))
      (hd : q ∣ 1 + 181 ^ h) : q ∈ S :=
    S_mem hp (@core_support_gen k h) E hq hq2 hqout
      (((hd.mul_left (1 + 19 ^ k)).mul_left (2 ^ a + 1)).mul_right _)
  have shift_mem {p q : ℕ} (hpS : p ∈ S) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqout : q ∉ ({19, 181} : Finset ℕ)) (hd : q ∣ p + 1) : q ∈ S :=
    S_mem hp (@core_support_gen k h) E hq hq2 hqout
      ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hpS)).mul_left _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm8
    have hd4 : 1 + 181 ^ 4 ∣ 1 + 181 ^ h :=
      one_add_pow_dvd_of_odd_quot ⟨h / 4, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 301993 ∣ 1 + 181 ^ 4 := by norm_num
    have hS1 : 301993 ∈ S := mem_of_h (by norm_num) (by decide) (by decide) (hq1.trans hd4)
    have hS2 : 11 ∈ S := shift_mem hS1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hno3 11 hS2 (by decide) (by decide)
  · intro hm12
    have hd6 : 1 + 181 ^ 6 ∣ 1 + 181 ^ h :=
      one_add_pow_dvd_of_odd_quot ⟨h / 6, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 241 ∣ 1 + 181 ^ 6 := by norm_num
    have hS1 : 241 ∈ S := mem_of_h (by norm_num) (by decide) (by decide) (hq1.trans hd6)
    apply S_sq hp (@core_support_gen k h) E (c := 11) (by norm_num) (by decide) (by decide)
    have hsq : 11 * 11 ∣ 241 + 1 := by decide
    exact (hsq.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hS1)).mul_left _
  · intro hm16
    have hd8 : 1 + 181 ^ 8 ∣ 1 + 181 ^ h :=
      one_add_pow_dvd_of_odd_quot ⟨h / 8, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 17 ∣ 1 + 181 ^ 8 := by norm_num
    have hS1 : 17 ∈ S := mem_of_h (by norm_num) (by decide) (by decide) (hq1.trans hd8)
    exact hno3 17 hS1 (by decide) (by decide)
  · intro hm32
    have hd16 : 1 + 181 ^ 16 ∣ 1 + 181 ^ h :=
      one_add_pow_dvd_of_odd_quot ⟨h / 16, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 6113 ∣ 1 + 181 ^ 16 := by norm_num
    have hS1 : 6113 ∈ S := mem_of_h (by norm_num) (by decide) (by decide) (hq1.trans hd16)
    exact hno3 6113 hS1 (by decide) (by decide)

/-- Eliminates all binary exponents `a % 4 = 2` whose odd half `a / 2` is divisible by any
`d ∈ {5, 7, 9, 11, 13, 17, 19, 23}`, forcing `58 ≤ a` whenever `18 ≤ a`. -/
private theorem binary_exp_refine {k h a : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (ha : a % 4 = 2) (ha18 : 18 ≤ a)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p)) :
    58 ≤ a ∧ ∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ a / 2 := by
  obtain ⟨_, _, hno5, hno3⟩ := three_five_exhaustion hp ha E
  have seed_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqout : q ∉ ({19, 181} : Finset ℕ))
      (hd : q ∣ 2 ^ a + 1) : q ∈ S :=
    S_mem hp (@core_support_gen k h) E hq hq2 hqout ((hd.mul_right _).mul_right _)
  have shift_mem {p q : ℕ} (hpS : p ∈ S) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqout : q ∉ ({19, 181} : Finset ℕ)) (hd : q ∣ p + 1) : q ∈ S :=
    S_mem hp (@core_support_gen k h) E hq hq2 hqout
      ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hpS)).mul_left _)
  have hnodvd : ∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ a / 2 := by
    intro d hd_in hd_dvd
    have hpow := two_pow_two_d_dvd_of_mod4_two ha hd_dvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply S_sq hp (@core_support_gen k h) E (c := 5) (by norm_num) (by decide) (by decide)
      have h25 : 5 * 5 ∣ 2 ^ (2 * 5) + 1 := by decide
      exact ((h25.trans hpow).mul_right _).mul_right _
    · have h29 : 29 ∣ 2 ^ (2 * 7) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h29.trans hpow)
      exact hno3 29 hS1 (by decide) (by decide)
    · have h109 : 109 ∣ 2 ^ (2 * 9) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h109.trans hpow)
      exact hno5 109 hS1 (by decide)
    · have h397 : 397 ∣ 2 ^ (2 * 11) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h397.trans hpow)
      have hS2 := shift_mem hS1 (by norm_num) (by decide) (by decide) (by decide : 199 ∣ 397 + 1)
      exact hno5 199 hS2 (by decide)
    · have h53 : 53 ∣ 2 ^ (2 * 13) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h53.trans hpow)
      exact hno3 53 hS1 (by decide) (by decide)
    · have h137 : 137 ∣ 2 ^ (2 * 17) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h137.trans hpow)
      exact hno3 137 hS1 (by decide) (by decide)
    · have h229 : 229 ∣ 2 ^ (2 * 19) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h229.trans hpow)
      exact hno5 229 hS1 (by decide)
    · have h1013 : 1013 ∣ 2 ^ (2 * 23) + 1 := by norm_num
      have hS1 := seed_mem (by norm_num) (by decide) (by decide) (h1013.trans hpow)
      exact hno3 1013 hS1 (by decide) (by decide)
  refine ⟨?_, hnodvd⟩
  by_contra! hlt58
  set m := a / 2
  have hm_ge9 : 9 ≤ m := by omega
  have hm_lt29 : m < 29 := by omega
  have hm_odd : m % 2 = 1 := by omega
  have hex : ∃ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), d ∣ m :=
    (by decide : ∀ x : Fin 29, 9 ≤ x.val → x.val % 2 = 1 →
      ∃ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), d ∣ x.val) ⟨m, hm_lt29⟩ hm_ge9 hm_odd
  obtain ⟨d, hd_mem, hdm⟩ := hex
  exact hnodvd d hd_mem hdm


/-- Eliminates five infinite congruence classes of even `19`-exponents `k`:
`k % 8 = 4`, `k % 12 = 6`, `k % 16 = 8`, `k % 28 = 14`, and `k % 32 = 16`. -/
private theorem k_congruences_excluded {k h a : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (ha : a % 4 = 2)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p)) :
    k % 8 ≠ 4 ∧ k % 12 ≠ 6 ∧ k % 16 ≠ 8 ∧ k % 28 ≠ 14 ∧ k % 32 ≠ 16 := by
  obtain ⟨_, _, _, hno3⟩ := three_five_exhaustion hp ha E
  have mem_of_k {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqout : q ∉ ({19, 181} : Finset ℕ))
      (hd : q ∣ 1 + 19 ^ k) : q ∈ S :=
    S_mem hp (@core_support_gen k h) E hq hq2 hqout
      (((hd.mul_right (1 + 181 ^ h)).mul_left (2 ^ a + 1)).mul_right _)
  have shift_mem {p q : ℕ} (hpS : p ∈ S) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqout : q ∉ ({19, 181} : Finset ℕ)) (hd : q ∣ p + 1) : q ∈ S :=
    S_mem hp (@core_support_gen k h) E hq hq2 hqout
      ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hpS)).mul_left _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro km8
    have hd4 : 1 + 19 ^ 4 ∣ 1 + 19 ^ k :=
      one_add_pow_dvd_of_odd_quot ⟨k / 4, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 17 ∣ 1 + 19 ^ 4 := by norm_num
    have hS1 : 17 ∈ S := mem_of_k (by norm_num) (by decide) (by decide) (hq1.trans hd4)
    exact hno3 17 hS1 (by decide) (by decide)
  · intro km12
    have hd6 : 1 + 19 ^ 6 ∣ 1 + 19 ^ k :=
      one_add_pow_dvd_of_odd_quot ⟨k / 6, by omega⟩ (Nat.odd_iff.mpr (by omega))
    apply S_sq hp (@core_support_gen k h) E (c := 13) (by norm_num) (by decide) (by decide)
    have h169 : 13 * 13 ∣ 1 + 19 ^ 6 := by norm_num
    exact (((h169.trans hd6).mul_right (1 + 181 ^ h)).mul_left (2 ^ a + 1)).mul_right _
  · intro km16
    have hd8 : 1 + 19 ^ 8 ∣ 1 + 19 ^ k :=
      one_add_pow_dvd_of_odd_quot ⟨k / 8, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 563377 ∣ 1 + 19 ^ 8 := by norm_num
    have hS1 : 563377 ∈ S := mem_of_k (by norm_num) (by decide) (by decide) (hq1.trans hd8)
    have hS2 : 101 ∈ S := shift_mem hS1 (by norm_num) (by decide) (by decide) (by norm_num)
    exact hno3 101 hS2 (by decide) (by decide)
  · intro km28
    have hd14 : 1 + 19 ^ 14 ∣ 1 + 19 ^ k :=
      one_add_pow_dvd_of_odd_quot ⟨k / 14, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 29 ∣ 1 + 19 ^ 14 := by norm_num
    have hS1 : 29 ∈ S := mem_of_k (by norm_num) (by decide) (by decide) (hq1.trans hd14)
    exact hno3 29 hS1 (by decide) (by decide)
  · intro km32
    have hd16 : 1 + 19 ^ 16 ∣ 1 + 19 ^ k :=
      one_add_pow_dvd_of_odd_quot ⟨k / 16, by omega⟩ (Nat.odd_iff.mpr (by omega))
    have hq1 : 97 ∣ 1 + 19 ^ 16 := by norm_num
    have hS1 : 97 ∈ S := mem_of_k (by norm_num) (by decide) (by decide) (hq1.trans hd16)
    apply S_sq hp (@core_support_gen k h) E (c := 7) (by norm_num) (by decide) (by decide)
    have h49 : 7 * 7 ∣ 97 + 1 := by decide
    exact (h49.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hS1)).mul_left _

/-- Singly-even `19`-exponent branch (`k % 4 = 2`, `10 ≤ k`, `k % 12 ≠ 6`, `k % 28 ≠ 14`) with
sieved `h` and `58 ≤ a`. -/
def H1 : Prop :=
  ∀ k h : ℕ, k % 4 = 2 → 10 ≤ k → k % 12 ≠ 6 → k % 28 ≠ 14 →
    Even h → 2 ≤ h → (h % 4 = 2 ∨ 32 ∣ h) → h % 12 ≠ 6 →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 4 = 2 ∧ 58 ≤ a ∧
      (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ a / 2) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Deep `2`-adic `19`-exponent branch (`32 ∣ k`, `32 ≤ k`) with sieved `h` and `58 ≤ a`. -/
def H2 : Prop :=
  ∀ k h : ℕ, 32 ∣ k → 32 ≤ k →
    Even h → 2 ≤ h → (h % 4 = 2 ∨ 32 ∣ h) → h % 12 ≠ 6 →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 4 = 2 ∧ 58 ≤ a ∧
      (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ a / 2) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

private theorem k_shape_of_sieve {k : ℕ} (hev_k : Even k) (hk4 : 4 ≤ k)
    (nk8 : k % 8 ≠ 4) (nk12 : k % 12 ≠ 6) (nk16 : k % 16 ≠ 8) (nk32 : k % 32 ≠ 16) :
    (k % 4 = 2 ∧ 10 ≤ k) ∨ (32 ∣ k ∧ 32 ≤ k) := by
  obtain ⟨m, rfl⟩ := hev_k
  omega

private theorem h_shape_of_sieve {h : ℕ} (hev_h : Even h)
    (nh8 : h % 8 ≠ 4) (nh16 : h % 16 ≠ 8) (nh32 : h % 32 ≠ 16) :
    h % 4 = 2 ∨ 32 ∣ h := by
  obtain ⟨m, rfl⟩ := hev_h
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1.H2 := by
  intro h1 h2 k h hev_k hk4 hev_h hh2
  have hk2 : 2 ≤ k := le_trans (by decide) hk4
  by_cases hbad_k : k % 8 = 4 ∨ k % 12 = 6 ∨ k % 16 = 8 ∨ k % 28 = 14 ∨ k % 32 = 16
  · refine Set.finite_empty.subset ?_
    rintro a ⟨ha4, ha18, S, _, _, hpS, E⟩
    obtain ⟨hps, _, heq⟩ := balance_of_test_gen hk2 hh2 (lt_of_lt_of_le (by decide) ha18) hpS E
    obtain ⟨nk8, nk12, nk16, nk28, nk32⟩ := k_congruences_excluded hps ha4 heq
    rcases hbad_k with c | c | c | c | c
    · exact nk8 c
    · exact nk12 c
    · exact nk16 c
    · exact nk28 c
    · exact nk32 c
  by_cases hbad_h : h % 8 = 4 ∨ h % 12 = 6 ∨ h % 16 = 8 ∨ h % 32 = 16
  · refine Set.finite_empty.subset ?_
    rintro a ⟨ha4, ha18, S, _, _, hpS, E⟩
    obtain ⟨hps, _, heq⟩ := balance_of_test_gen hk2 hh2 (lt_of_lt_of_le (by decide) ha18) hpS E
    obtain ⟨nh8, nh12, nh16, nh32⟩ := h_congruences_excluded hps ha4 heq
    rcases hbad_h with c | c | c | c
    · exact nh8 c
    · exact nh12 c
    · exact nh16 c
    · exact nh32 c
  simp only [not_or] at hbad_k hbad_h
  obtain ⟨nk8, nk12, nk16, nk28, nk32⟩ := hbad_k
  obtain ⟨nh8, nh12, nh16, nh32⟩ := hbad_h
  have hh_shape : h % 4 = 2 ∨ 32 ∣ h := h_shape_of_sieve hev_h nh8 nh16 nh32
  rcases k_shape_of_sieve hev_k hk4 nk8 nk12 nk16 nk32 with ⟨km4_2, hk10⟩ | ⟨k32_dvd, hk32⟩
  · refine (h1 k h km4_2 hk10 nk12 nk28 hev_h hh2 hh_shape nh12).subset ?_
    rintro a ⟨ha4, ha18, S, hScard, hSsub, hpS, E⟩
    obtain ⟨hps, _, heq⟩ := balance_of_test_gen hk2 hh2 (lt_of_lt_of_le (by decide) ha18) hpS E
    obtain ⟨ha58, hnodvd⟩ := binary_exp_refine hps ha4 ha18 heq
    exact ⟨ha4, ha58, hnodvd, S, hScard, hSsub, hpS, E⟩
  · refine (h2 k h k32_dvd hk32 hev_h hh2 hh_shape nh12).subset ?_
    rintro a ⟨ha4, ha18, S, hScard, hSsub, hpS, E⟩
    obtain ⟨hps, _, heq⟩ := balance_of_test_gen hk2 hh2 (lt_of_lt_of_le (by decide) ha18) hpS E
    obtain ⟨ha58, hnodvd⟩ := binary_exp_refine hps ha4 ha18 heq
    exact ⟨ha4, ha58, hnodvd, S, hScard, hSsub, hpS, E⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R1
