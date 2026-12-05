import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2

Step H1 of the parent reduction is the thin 3967 branch with `a % 32 = 16` (`a = padicValNat 2 n`), where
`65537 = F_4` is a repeated prime of `n` with `16 ∣ e`, `e % 64 ≠ 32`, `e % 128 ≠ 64` (`e = n.factorization 65537`).
The primes of `n` below 5057 are 2, 3, 5, 7, 19, 31, 223, 607, 3967 and every repeated odd prime is at least 25000,
so every prime of `n` below 25000 is simple.

Tools (all proved here from the balance equation `∏ (1 + p ^ e p) = 2 * n`): for a prime `z ∣ n` the unitary factor
`z ^ e z + 1` divides `2 * n`; if `e z % (2 * d) = d` then `z ^ d + 1 ∣ z ^ e z + 1`; if `a % (2 * c) = c` then every
odd divisor of `2 ^ c + 1` divides `n`; a prime below 5057 outside the list cannot divide `n`; and 3, 5, 31 have the
simple sources 5, 19, 3967 (6 = 2 * 3, 20 = 4 * 5, 3968 = 128 * 31), so they cannot divide a second unitary factor.

Proved here, with no extra hypothesis:
* seven new excluded divisors of `a`: none of 17, 31, 41, 83, 95, 109, 229 divides `a`. For such `u` the prime `p`
  below divides `2 ^ (16 * u) + 1`, hence `n`; it is simple, and `p + 1` has a forbidden prime factor:
  17: 5441 (3 ∣ 5442); 31: 5953 (13 ∣ 5954); 41: 7873 (31 ∣ 7874); 83: 15937 (13 ∣ 15938);
  95: 12161 (3 ∣ 12162); 109: 6977 (3 ∣ 6978); 229: 14657 (3 ∣ 14658);
* the exponent of 65537 satisfies `e % 32 = 16` or `128 ∣ e`;
* `H1`, `e % 32 = 16`: the prime `y = 4365089` divides `65537 ^ 16 + 1`, hence `n`, and
  `2 ∣ e y`, `y ^ 2 ∣ n`, `e y % 16 ≠ 8`, `e y % 32 ≠ 16`, `e y % 64 ≠ 32`, `e y % 256 ≠ 128`,
  `e y % 1024 ≠ 512`, `e y % 4096 ≠ 2048`
  (17 ∣ y + 1, 97 ∣ y ^ 8 + 1, 193 ∣ y ^ 16 + 1, 769 ∣ y ^ 32 + 1, 257 ∣ y ^ 128 + 1;
  13313 ∣ y ^ 512 + 1 with 13313 simple and 3 ∣ 13314; 12289 ∣ y ^ 2048 + 1 with 12289 simple and 5 ∣ 12290);
* `H2`, `128 ∣ e`: `65537 ^ 128 ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2

-- The unitary factor of a prime of n divides 2 * n.
theorem ufactor_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e : z ^ n.factorization z + 1 = 1 + z ^ n.factorization z := add_comm _ _
  rw [e]
  exact hd

theorem odd_prime_dvd {n c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ 2 * n) : c ∣ n := by
  rcases (Nat.Prime.dvd_mul hc).mp hd with h2 | hn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2) hc2
  · exact hn

theorem pow_layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem layer_dvd {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ z ^ d + 1) (hl : n.factorization z % (2 * d) = d) : c ∣ n :=
  odd_prime_dvd hc hc2 ((hcd.trans (pow_layer hl)).trans (ufactor_dvd h hz hzn))

-- Two different primes of n whose unitary factors share a divisor c give c * c ∣ 2 * n.
theorem two_sources {n p q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hcp : c ∣ p ^ n.factorization p + 1)
    (hcq : c ∣ q ^ n.factorization q + 1) : c * c ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
  rw [Finset.prod_pair hpq, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e1 : 1 + p ^ n.factorization p = p ^ n.factorization p + 1 := add_comm _ _
  have e2 : 1 + q ^ n.factorization q = q ^ n.factorization q + 1 := add_comm _ _
  rw [e1, e2] at hd
  exact (mul_dvd_mul hcp hcq).trans hd

theorem simple_fact {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn hpn
  have small : ¬ 2 ≤ n.factorization p := fun big => hsq ((hp.pow_dvd_iff_le_factorization hn).mpr big)
  omega

-- A prime below 5057 outside the list cannot divide a layer of a prime of n.
theorem wl_layer {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (hz : z.Prime) (hzn : z ∣ n) (hc : c.Prime) (hlt : c < 5057)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607 ∧ c ≠ 3967)
    (hcd : c ∣ z ^ d + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hcn := layer_dvd h hz hzn hc hne.1 hcd hl
  rcases hw c hc hcn hlt with e | e | e | e | e | e | e | e | e <;> omega

-- A prime c below 128 with a simple source p has no second source.
theorem dup_layer {n z d c p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hc : c.Prime) (hc2 : c ≠ 2) (hclt : c < 128) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n)
    (hcp : c ∣ p + 1) (hz : z.Prime) (hzp : z ≠ p) (hzn : z ∣ n) (hcd : c ∣ z ^ d + 1) :
    n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hn : n ≠ 0 := h.2.ne'
  have fp : n.factorization p = 1 := simple_fact hn hp hpn hpsq
  have hts := two_sources h (p := p) (q := z) (c := c) hp hz (Ne.symm hzp) hpn hzn
    (by rw [fp, pow_one]; exact hcp) (hcd.trans (pow_layer hl))
  have hc1 : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  have hcop : Nat.Coprime (c * c) 2 := Nat.Coprime.mul_left hc1 hc1
  have hcc : c * c ∣ n := hcop.dvd_of_dvd_mul_left hts
  have h128 := (hadm1 c ((hS c).mpr ⟨hc, hc2, by rw [pow_two]; exact hcc⟩)).1
  omega

theorem small_not_sq {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 128) : ¬ p ^ 2 ∣ n := fun hd => by
  have h128 := (hadm1 p ((hS p).mpr ⟨hp, hp2, hd⟩)).1
  omega

theorem below_floor_not_sq {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 25000) : ¬ p ^ 2 ∣ n := fun hd => by
  have hge := hfloor p ((hS p).mpr ⟨hp, hp2, hd⟩)
  omega

theorem pow_of_dvd {n z k : ℕ} (hn : n ≠ 0) (hz : z.Prime) (hzn : z ∣ n)
    (hd : k ∣ n.factorization z) : z ^ k ∣ n := by
  have pos := hz.factorization_pos_of_dvd hn hzn
  exact (hz.pow_dvd_iff_le_factorization hn).mpr (Nat.le_of_dvd pos hd)

theorem pow_pow_dvd {c z d j : ℕ} (h : c ∣ (z ^ d) ^ j + 1) : c ∣ z ^ (d * j) + 1 := by
  rw [← pow_mul] at h
  exact h

-- A divisor of 2 ^ c + 1 coprime to 2 divides n when a is an odd multiple of c.
theorem two_layer_dvd {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hl : padicValNat 2 n % (2 * c) = c) (hcop : Nat.Coprime d 2) (hd : d ∣ 2 ^ c + 1) : d ∣ n := by
  have hu := ufactor_dvd h Nat.prime_two h2
  rw [Nat.factorization_def n Nat.prime_two] at hu
  exact hcop.dvd_of_dvd_mul_left ((hd.trans (pow_layer hl)).trans hu)

theorem excl_17 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 17 ∣ padicValNat 2 n := by
  intro hu
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have pp : Nat.Prime 5441 := by norm_num
  have hl : padicValNat 2 n % (2 * (17 * 16)) = 17 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 5441 ∣ n := two_layer_dvd h h2 (c := 17 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 5441 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 5441 % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_31 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h2 : 2 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 31 ∣ padicValNat 2 n := by
  intro hu
  have pp : Nat.Prime 5953 := by norm_num
  have hl : padicValNat 2 n % (2 * (31 * 16)) = 31 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 5953 ∣ n := two_layer_dvd h h2 (c := 31 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 5953 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 5953 % (2 * 1) ≠ 1 :=
    wl_layer h hw pp hpn (c := 13) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_41 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h3967 : 3967 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 41 ∣ padicValNat 2 n := by
  intro hu
  have s3967 : ¬ 3967 ^ 2 ∣ n := below_floor_not_sq hS hfloor (by norm_num) (by norm_num) (by norm_num)
  have pp : Nat.Prime 7873 := by norm_num
  have hl : padicValNat 2 n % (2 * (41 * 16)) = 41 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 7873 ∣ n := two_layer_dvd h h2 (c := 41 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 7873 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 7873 % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 31) (p := 3967) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h3967 s3967 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_83 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h2 : 2 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 83 ∣ padicValNat 2 n := by
  intro hu
  have pp : Nat.Prime 15937 := by norm_num
  have hl : padicValNat 2 n % (2 * (83 * 16)) = 83 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 15937 ∣ n := two_layer_dvd h h2 (c := 83 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 15937 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 15937 % (2 * 1) ≠ 1 :=
    wl_layer h hw pp hpn (c := 13) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_95 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 95 ∣ padicValNat 2 n := by
  intro hu
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have pp : Nat.Prime 12161 := by norm_num
  have hl : padicValNat 2 n % (2 * (95 * 16)) = 95 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 12161 ∣ n := two_layer_dvd h h2 (c := 95 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 12161 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 12161 % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_109 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 109 ∣ padicValNat 2 n := by
  intro hu
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have pp : Nat.Prime 6977 := by norm_num
  have hl : padicValNat 2 n % (2 * (109 * 16)) = 109 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 6977 ∣ n := two_layer_dvd h h2 (c := 109 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 6977 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 6977 % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_229 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 229 ∣ padicValNat 2 n := by
  intro hu
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have pp : Nat.Prime 14657 := by norm_num
  have hl : padicValNat 2 n % (2 * (229 * 16)) = 229 * 16 := by
    clear * - h32 hu
    omega
  have hpn : 14657 ∣ n := two_layer_dvd h h2 (c := 229 * 16) hl (by norm_num) (pow_pow_dvd (by decide))
  have f1 : n.factorization 14657 = 1 :=
    simple_fact h.2.ne' pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
  have hk : n.factorization 14657 % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
  rw [f1] at hk
  exact hk (by norm_num)

theorem excl_all {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h3967 : 3967 ∣ n) (h32 : padicValNat 2 n % 32 = 16) :
    ∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excl_17 h hS hadm1 hfloor h2 h5 h32
  · exact excl_31 h hS hfloor hw h2 h32
  · exact excl_41 h hS hadm1 hfloor h2 h3967 h32
  · exact excl_83 h hS hfloor hw h2 h32
  · exact excl_95 h hS hadm1 hfloor h2 h5 h32
  · exact excl_109 h hS hadm1 hfloor h2 h5 h32
  · exact excl_229 h hS hadm1 hfloor h2 h5 h32

theorem dvd2 {e : ℕ} (k0 : e % 2 ≠ 1) : 2 ∣ e := by omega

theorem split_exp {e : ℕ} (h16 : 16 ∣ e) (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) :
    e % 32 = 16 ∨ 128 ∣ e := by omega

set_option maxHeartbeats 1600000 in
theorem y_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hy : 4365089 ∣ n) :
    2 ∣ n.factorization 4365089 ∧ 4365089 ^ 2 ∣ n ∧ n.factorization 4365089 % 16 ≠ 8 ∧ n.factorization 4365089 % 32 ≠ 16 ∧
    n.factorization 4365089 % 64 ≠ 32 ∧ n.factorization 4365089 % 256 ≠ 128 ∧ n.factorization 4365089 % 1024 ≠ 512 ∧
    n.factorization 4365089 % 4096 ≠ 2048 := by
  have hn : n ≠ 0 := h.2.ne'
  have py : Nat.Prime 4365089 := by norm_num
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have s19 : ¬ 19 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have k0 : n.factorization 4365089 % 2 ≠ 1 := wl_layer h hw py hy (c := 17) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k3 : n.factorization 4365089 % 16 ≠ 8 := wl_layer h hw py hy (c := 97) (d := 8) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k4 : n.factorization 4365089 % 32 ≠ 16 := wl_layer h hw py hy (c := 193) (d := 16) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k5 : n.factorization 4365089 % 64 ≠ 32 := wl_layer h hw py hy (c := 769) (d := 32) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k7 : n.factorization 4365089 % 256 ≠ 128 := wl_layer h hw py hy (c := 257) (d := 128) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k9 : n.factorization 4365089 % 1024 ≠ 512 := by
    intro hl
    have pp : Nat.Prime 13313 := by norm_num
    have hpn : 13313 ∣ n := layer_dvd h py hy pp (by norm_num) (d := 256 * 2) (pow_pow_dvd (by decide)) hl
    have f1 : n.factorization 13313 = 1 :=
      simple_fact hn pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
    have hk : n.factorization 13313 % (2 * 1) ≠ 1 :=
      dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h5 s5 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
    rw [f1] at hk
    exact hk (by norm_num)
  have k11 : n.factorization 4365089 % 4096 ≠ 2048 := by
    intro hl
    have pp : Nat.Prime 12289 := by norm_num
    have hpn : 12289 ∣ n := layer_dvd h py hy pp (by norm_num) (d := 256 * 8) (pow_pow_dvd (by decide)) hl
    have f1 : n.factorization 12289 = 1 :=
      simple_fact hn pp hpn (below_floor_not_sq hS hfloor pp (by norm_num) (by norm_num))
    have hk : n.factorization 12289 % (2 * 1) ≠ 1 :=
      dup_layer h hS hadm1 (c := 5) (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h19 s19 (by norm_num) pp (by norm_num) hpn (d := 1) (by decide)
    rw [f1] at hk
    exact hk (by norm_num)
  have hd : 2 ∣ n.factorization 4365089 := dvd2 k0
  exact ⟨hd, pow_of_dvd hn py hy hd, k3, k4, k5, k7, k9, k11⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    2 ∣ n.factorization 4365089 → 4365089 ^ 2 ∣ n → n.factorization 4365089 % 16 ≠ 8 → n.factorization 4365089 % 32 ≠ 16 →
    n.factorization 4365089 % 64 ≠ 32 → n.factorization 4365089 % 256 ≠ 128 → n.factorization 4365089 % 1024 ≠ 512 →
    n.factorization 4365089 % 4096 ≠ 2048 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    128 ∣ n.factorization 65537 → 65537 ^ 128 ∣ n →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h223 h607 h3967 h80 hthin hfloor
    h8191 n8191 h32 hexcl hzS hz16 hz64 hz128
  have hn : n ≠ 0 := h.2.ne'
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((show 1 ≤ 80 by norm_num).trans h80)
  have pz : Nat.Prime 65537 := by norm_num
  have hzn : 65537 ∣ n := (dvd_pow_self 65537 two_ne_zero).trans ((hS 65537).mp hzS).2.2
  have hex := excl_all h hS hadm1 hfloor hw h2 h5 h3967 h32
  rcases split_exp hz16 hz64 hz128 with c4 | c7
  · have hy : 4365089 ∣ n := layer_dvd h pz hzn (by norm_num) (by norm_num) (d := 16) (by decide) c4
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := y_facts h hS hadm1 hfloor hw h5 h19 hy
    exact (hA n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h223 h607 h3967 h80 hthin hfloor
      h8191 n8191 h32 hexcl hzS hz16 hz64 hz128 hex c4 y1 y2 y3 y4 y5 y6 y7 y8).trans (le_max_left A B)
  · exact (hB n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h223 h607 h3967 h80 hthin hfloor
      h8191 n8191 h32 hexcl hzS hz16 hz64 hz128 hex c7 (pow_of_dvd hn pz hzn c7)).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2
