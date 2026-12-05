import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1

/-!
The ordinary prime 127 has a unique source of the form q + 1. Neither
seed can supply it, since 127 is 3 modulo 4 and both exponents are even.
The primes 3, 5, 7, 13 and 127 already use enough of the abundancy budget
that, when 13 is ordinary, no other ordinary prime at most 130 is possible.
This rules out all suppliers q below 39877 except 34543 for z = 17 and
36067 for z = 71. Neither exception can itself be supplied by a seed.

The three hypotheses follow q back to the binary seed, the repeated-prime
seed, or another ordinary prime. The balance and abundancy lemmas are
from the merged ancestor reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one mod_four_of_dvd_one_add_pow_even prime_dvd_prime_pow two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1 (lower_kill setup5)

private theorem balance_sources {a e z p : ℕ} {P : Finset ℕ}
    (hp : p.Prime) (hpP : p ∈ P)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * z ^ e * ∏ r ∈ P, r) :
    p ∣ 2 ^ a + 1 ∨ p ∣ 1 + z ^ e ∨ ∃ r ∈ P, p ∣ r + 1 := by
  have hd := (Finset.dvd_prod_of_mem (fun r => r) hpP).mul_left (2 ^ (a + 1) * z ^ e)
  rw [← balance] at hd
  rcases hp.dvd_mul.mp hd with hseed | hprod
  · rcases hp.dvd_mul.mp hseed with hbinary | hrepeated
    · exact Or.inl hbinary
    · exact Or.inr (Or.inl hrepeated)
  · exact Or.inr (Or.inr ((Prime.dvd_finsetProd_iff hp.prime _).mp hprod))

private theorem no_small_ordinary {a e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h127 : 127 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hle : p ≤ 130) (hdistinct : p ∉ ({3, 5, 7, 13, 127} : Finset ℕ)) :
    False := by
  refine lower_kill hP hz balance (S := insert p {3, 5, 7, 13, 127}) ?_ ?_
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert hdistinct]
    have hpos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    have hp130 : (p : ℚ) ≤ 130 := by exact_mod_cast hle
    have hinv : (130 : ℚ)⁻¹ ≤ (p : ℚ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hpos hp130
    norm_num [Finset.prod_insert]
    calc
      (2 : ℚ) ≤ (1 + (130 : ℚ)⁻¹) * (16384 / 8255) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hinv 1) (by norm_num)

private theorem small_cofactors {k : ℕ} (hlt : k < 314) (hmod : k % 6 = 2)
    (hp : (127 * k - 1).Prime) :
    7 ∣ k ∨ 5 ∣ k ∨ 13 ∣ k ∨ 127 ∣ k ∨
      (∃ p ∈ ([29, 31, 37, 61, 73, 103] : List ℕ), p ∣ k) ∨ k = 272 ∨ k = 284 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 6 * j + 2 := ⟨k / 6, by omega⟩
  have hj : j < 52 := by omega
  interval_cases j <;> first | decide | norm_num at hp

private theorem listed_bounds {z : ℕ}
    (hz : z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ)) :
    11 ≤ z ∧ z ≠ 127 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 1000000 in
private theorem supplier_bounds {a e z q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hzlist : z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ))
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) (h7 : 7 ∈ P) (h13 : z ≠ 13 → 13 ∈ P) (h127 : 127 ∈ P)
    (hn13 : z ≠ 13 → ∀ p ∈ P, ¬13 ∣ p + 1) (hq : q ∈ P) (hd : 127 ∣ q + 1) :
    1777 ≤ q ∧ q % 3 = 1 ∧
      (z = 13 ∨ (z = 17 ∧ q = 34543) ∨ (z = 71 ∧ q = 36067) ∨ 39877 ≤ q) := by
  obtain ⟨hz11, hz127⟩ := listed_bounds hzlist
  obtain ⟨h3, h5, no5, only3⟩ := setup5 hP hz (by omega) balance ha
  obtain ⟨close, -, unique, -, -, noSquare, -, -⟩ := facts hP (prime_dvd_prime_pow hz) balance
  have bound := Nat.le_of_dvd (by omega : 0 < q + 1) hd
  obtain ⟨k, hk⟩ := hd
  have hqodd := Nat.odd_iff.mp ((hP q hq).1.odd_of_ne_two (hP q hq).2)
  have hq3 : q % 3 = 1 := by
    have h3q : ¬3 ∣ q := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp h
      omega
    have h3next : ¬3 ∣ q + 1 := fun h => by have eq := only3 q hq h; omega
    omega
  have hk6 : k % 6 = 2 := by omega
  have hpoly : q = 127 * k - 1 := by omega
  have hkprime : (127 * k - 1).Prime := hpoly ▸ (hP q hq).1
  have hk14 : 14 ≤ k := by
    by_contra! hlt
    have hcases : k = 2 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl <;> norm_num at hkprime
  refine ⟨by omega, hq3, ?_⟩
  by_cases hz13 : z = 13
  · exact Or.inl hz13
  right
  by_cases hlarge : 39877 ≤ q
  · exact Or.inr (Or.inr hlarge)
  have hsmall : k < 314 := by omega
  have into (p : ℕ) (hp : p ∣ k) : p ∣ q + 1 := by
    rw [hk]
    exact hp.mul_left _
  have blocked (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp130 : p ≤ 130)
      (hdistinct : p ∉ ({3, 5, 7, 13, 127} : Finset ℕ)) (hdp : p ∣ q + 1) : p = z := by
    by_contra hne
    have hpP := close p hp hp2 (by simpa using hne) q hq hdp
    exact no_small_ordinary hP hz balance h3 h5 h7 (h13 hz13) h127 hpP hp130 hdistinct
  rcases small_cofactors hsmall hk6 hkprime with h7k | h5k | h13k | h127k | ⟨p, hp, hpk⟩ | heq | heq
  · have eq := unique 7 (by norm_num) (by norm_num) (by simp; omega) q hq 13 (h13 hz13)
        (into 7 h7k) (by decide)
    omega
  · exact (no5 q hq (into 5 h5k)).elim
  · exact (hn13 hz13 q hq (into 13 h13k)).elim
  · have hsq : 127 * 127 ∣ q + 1 := by rw [hk]; exact mul_dvd_mul_left 127 h127k
    exact (noSquare 127 (by norm_num) (by norm_num) (by simpa using Ne.symm hz127) q hq hsq).elim
  · have hprops : p.Prime ∧ p ≠ 2 ∧ p ≤ 130 ∧ p ∉ ({3, 5, 7, 13, 127} : Finset ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hpprime, hp2, hple, hpdistinct⟩ := hprops
    have hpz := blocked p hpprime hp2 hple hpdistinct (into p hpk)
    have bad : p ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ) := hpz.symm ▸ hzlist
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp bad
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at bad
  · have hp : 17 ∣ k := by rw [heq]; decide
    have hqeq : q = 34543 := hpoly.trans (by rw [heq])
    exact Or.inl ⟨(blocked 17 (by norm_num) (by norm_num) (by norm_num) (by decide) (into 17 hp)).symm,
      hqeq⟩
  · have hp : 71 ∣ k := by rw [heq]; decide
    have hqeq : q = 36067 := hpoly.trans (by rw [heq])
    exact Or.inr (Or.inl ⟨(blocked 71 (by norm_num) (by norm_num) (by norm_num) (by decide) (into 71 hp)).symm,
      hqeq⟩)

private theorem repeated_seed_mod_sixteen {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : e % 8 = 0) (hd : p ∣ 1 + z ^ e) : p % 16 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := (z : ZMod p) ^ (e / 8)
  have hzero := (ZMod.natCast_eq_zero_iff (1 + z ^ e) p).mpr hd
  push_cast at hzero
  have hy : y ^ 8 = -1 := by
    change ((z : ZMod p) ^ (e / 8)) ^ 8 = -1
    rw [← pow_mul, show e / 8 * 8 = e by omega]
    exact eq_neg_of_add_eq_zero_right hzero
  have htwo : (2 : ZMod p) ≠ 0 := fun h => hp2 <|
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h))
  have hnot : y ^ (2 ^ 3 : ℕ) ≠ 1 := by
    change y ^ 8 ≠ 1
    rw [hy]
    intro h
    apply htwo
    linear_combination -h
  have hfin : y ^ (2 ^ (3 + 1) : ℕ) = 1 := by
    change y ^ (8 * 2) = 1
    rw [pow_mul, hy]
    ring
  have horder : orderOf y = 2 ^ (3 + 1) := orderOf_eq_prime_pow hnot hfin
  have hynz : y ≠ 0 := by
    intro h
    simp [h] at hfin
  have hd16 := ZMod.orderOf_dvd_card_sub_one hynz
  rw [horder] at hd16
  change 16 ∣ p - 1 at hd16
  have hptwo := hp.two_le
  omega

set_option maxHeartbeats 1000000 in
private theorem supplier_cases {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hzlist : z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ))
    (h127 : 127 ∣ n) (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 8 = 0) (ha : padicValNat 2 n % 4 = 2) (h7 : 7 ∣ n) (h13 : 13 ∣ n)
    (hn13 : z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ z ∧ q ∣ n ∧ 127 ∣ q + 1 ∧ 1777 ≤ q ∧ q % 3 = 1 ∧
      ((q % 4 = 1 ∧ (z ≠ 13 → 39877 ≤ q) ∧ q ∣ 2 ^ padicValNat 2 n + 1) ∨
       (q % 16 = 1 ∧ (z ≠ 13 → 39877 ≤ q) ∧ q ∣ 1 + z ^ n.factorization z) ∨
       ((z = 13 ∨ (z = 17 ∧ q = 34543) ∨ (z = 71 ∧ q = 36067) ∨ 39877 ≤ q) ∧
        ∃ r : ℕ, r.Prime ∧ r ≠ z ∧ r ∣ n ∧ q ∣ r + 1 ∧ 2 * q ≤ r + 1)) := by
  obtain ⟨hz11, hz127⟩ := listed_bounds hzlist
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have mem (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩,
      by simpa using hpz⟩
  have dvd_n {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have ne_z {p : ℕ} (hp : p ∈ P) : p ≠ z := by simpa using (Finset.mem_filter.mp hp).2
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have haeven : Even (padicValNat 2 n) := ⟨padicValNat 2 n / 2, by omega⟩
  have heeven : Even (n.factorization z) := ⟨n.factorization z / 2, by omega⟩
  have h127prime : Nat.Prime 127 := by norm_num
  have h127P := mem 127 h127prime (by decide) (Ne.symm hz127) h127
  have h127binary : ¬127 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [add_comm]
    exact fun hd => (by decide : 127 % 4 ≠ 1)
      (mod_four_of_dvd_one_add_pow_even h127prime (by decide) haeven hd)
  have h127repeated : ¬127 ∣ 1 + z ^ n.factorization z := fun hd =>
    (by decide : 127 % 4 ≠ 1) (mod_four_of_dvd_one_add_pow_even h127prime (by decide) heeven hd)
  obtain ⟨q, hq, hq127⟩ := ((balance_sources h127prime h127P balance).resolve_left h127binary).resolve_left h127repeated
  obtain ⟨hqprime, hq2⟩ := hP q hq
  obtain ⟨hqmin, hq3, hclass⟩ := supplier_bounds hP hz hzlist balance ha
    (mem 7 (by norm_num) (by decide) (by omega) h7)
    (fun hne => mem 13 (by norm_num) (by decide) (Ne.symm hne) h13) h127P
    (fun hne p hp => hn13 hne p (hP p hp).1 (hP p hp).2 (ne_z hp) (dvd_n hp)) hq hq127
  have seed_bound (hmod : q % 4 = 1) (hne : z ≠ 13) : 39877 ≤ q := by
    rcases hclass with h | ⟨_, h⟩ | ⟨_, h⟩ | h
    · exact (hne h).elim
    · exact ((by decide : 34543 % 4 ≠ 1) (h ▸ hmod)).elim
    · exact ((by decide : 36067 % 4 ≠ 1) (h ▸ hmod)).elim
    · exact h
  refine ⟨q, hqprime, ne_z hq, dvd_n hq, hq127, hqmin, hq3, ?_⟩
  rcases balance_sources hqprime hq balance with hbinary | hrepeated | ⟨r, hr, hdr⟩
  · have hmod := mod_four_of_dvd_one_add_pow_even hqprime hq2 haeven
      (by simpa only [add_comm] using hbinary)
    exact Or.inl ⟨hmod, seed_bound hmod, hbinary⟩
  · have hmod := repeated_seed_mod_sixteen hqprime hq2 he hrepeated
    have hmod4 : q % 4 = 1 := by
      rw [← Nat.mod_mod_of_dvd q (by decide : 4 ∣ 16), hmod]
    exact Or.inr (Or.inl ⟨hmod, seed_bound hmod4, hrepeated⟩)
  · have hrsize := two_mul_le hqprime hq2 (hP r hr).1 (hP r hr).2 hdr
    exact Or.inr (Or.inr ⟨hclass, r, (hP r hr).1, ne_z hr, dvd_n hr, hdr, hrsize⟩)

/-- The supplier q is supplied by the binary seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ) → 127 ∣ n →
    (∀ s : List ℕ, (z, s) ∈ ([(17, [271, 577]), (17, [271, 1087, 2311]), (19, [151]),
      (23, [367]), (41, [163]), (53, [211]), (71, [283]), (79, [157]), (83, [331]),
      (97, [193]), (139, [277]), (157, [313]), (157, [5023])] : List (ℕ × List ℕ)) →
      ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ z → q ∣ n → 127 ∣ q + 1 → 1777 ≤ q → q % 3 = 1 →
    q % 4 = 1 → (z ≠ 13 → 39877 ≤ q) → q ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n ≤ A

/-- The supplier q is supplied by the repeated-prime seed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ) → 127 ∣ n →
    (∀ s : List ℕ, (z, s) ∈ ([(17, [271, 577]), (17, [271, 1087, 2311]), (19, [151]),
      (23, [367]), (41, [163]), (53, [211]), (71, [283]), (79, [157]), (83, [331]),
      (97, [193]), (139, [277]), (157, [313]), (157, [5023])] : List (ℕ × List ℕ)) →
      ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ z → q ∣ n → 127 ∣ q + 1 → 1777 ≤ q → q % 3 = 1 →
    q % 16 = 1 → (z ≠ 13 → 39877 ≤ q) → q ∣ 1 + z ^ n.factorization z → padicValNat 2 n ≤ A

/-- The supplier q is supplied by another ordinary prime. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ) → 127 ∣ n →
    (∀ s : List ℕ, (z, s) ∈ ([(17, [271, 577]), (17, [271, 1087, 2311]), (19, [151]),
      (23, [367]), (41, [163]), (53, [211]), (71, [283]), (79, [157]), (83, [331]),
      (97, [193]), (139, [277]), (157, [313]), (157, [5023])] : List (ℕ × List ℕ)) →
      ∃ p ∈ s, p ∣ n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 6 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    (z ≠ 13 → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → ¬13 ∣ p + 1) →
    ∀ q : ℕ, q.Prime → q ≠ z → q ∣ n → 127 ∣ q + 1 → 1777 ≤ q → q % 3 = 1 →
    (z = 13 ∨ (z = 17 ∧ q = 34543) ∨ (z = 71 ∧ q = 36067) ∨ 39877 ≤ q) →
    (∃ r : ℕ, r.Prime ∧ r ≠ z ∧ r ∣ n ∧ q ∣ r + 1 ∧ 2 * q ≤ r + 1) → padicValNat 2 n ≤ A

section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max B (max C D), ?_⟩
  intro n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
  obtain ⟨q, hqprime, hqz, hqn, hq127, hqmin, hq3, sources⟩ := supplier_cases hn hz hzlist h127 uniq he ha h7 h13 hn13
  rcases sources with ⟨hmod, hlarge, hbinary⟩ | ⟨hmod, hlarge, hrepeated⟩ | ⟨hclass, hr⟩
  · exact (hB n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
      q hqprime hqz hqn hq127 hqmin hq3 hmod hlarge hbinary).trans (le_max_left _ _)
  · exact (hC n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
      q hqprime hqz hqn hq127 hqmin hq3 hmod hlarge hrepeated).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
      q hqprime hqz hqn hq127 hqmin hq3 hclass hr).trans ((le_max_right _ _).trans (le_max_right _ _))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1
