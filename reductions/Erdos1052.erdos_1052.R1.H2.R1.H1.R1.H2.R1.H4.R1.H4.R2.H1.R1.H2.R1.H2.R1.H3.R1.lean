import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2.R1.H2.R1.H3
-- Credit: @sn31122

/-!
In the parent step the supplier q of 127 is itself supplied by an ordinary prime r,
with q dividing r + 1. This reduction removes the open-ended supplier chain.

In the kernel balance (2^a + 1)(1 + z^e) prod (p + 1) = 2^(a+1) z^e prod p every
ordinary prime p divides 2^a + 1, 1 + z^e, or s + 1 for another ordinary prime s, and in
the last case s is at least 2p - 1. Following suppliers from r therefore climbs strictly,
so by strong induction the chain ends at an ordinary prime t at least r that divides one of
the two seeds. Hence 2q is at most t + 1, and t is 1 modulo 3 because 5 is the only
ordinary prime whose successor is divisible by 3.

* H1: t divides the binary seed 2^(6u) + 1. Then t is 1 modulo 4, and the order of 2
  modulo t shows that some prime factor of u divides t - 1 (otherwise the order divides 12
  and t divides 4095).
* H2: t divides the repeated-prime seed 1 + z^e with 8 dividing e, so t is 1 modulo 16.

The balance and abundancy lemmas come from the merged ancestor reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one mod_four_of_dvd_one_add_pow_even two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1 (setup5)

theorem seed_sources {a e z p : ℕ} {P : Finset ℕ}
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

/-- Following suppliers upwards ends at a prime dividing one of the two seeds. -/
theorem chain_top {a e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * z ^ e * ∏ r ∈ P, r) (d : ℕ) :
    ∀ r ∈ P, P.sup id - r = d → ∃ t ∈ P, r ≤ t ∧ (t ∣ 2 ^ a + 1 ∨ t ∣ 1 + z ^ e) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hr hd
    obtain ⟨hrp, hr2⟩ := hP r hr
    rcases seed_sources hrp hr balance with hb | hz | ⟨s, hs, hdiv⟩
    · exact ⟨r, hr, le_rfl, Or.inl hb⟩
    · exact ⟨r, hr, le_rfl, Or.inr hz⟩
    · have hle := two_mul_le hrp hr2 (hP s hs).1 (hP s hs).2 hdiv
      have hr3 := hrp.two_le
      have hsup : s ≤ P.sup id := Finset.le_sup (f := id) hs
      obtain ⟨t, ht, hst, htt⟩ := ih (P.sup id - s) (by omega) s hs rfl
      exact ⟨t, ht, by omega, htt⟩

/-- A prime of the binary seed 2^(6u) + 1 above 13 is 1 modulo a prime factor of u. -/
theorem binary_witness {t u : ℕ} (ht : t.Prime) (hbig : 14 ≤ t)
    (hd : t ∣ 2 ^ (6 * u) + 1) : ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p ∣ t - 1 := by
  haveI : Fact t.Prime := ⟨ht⟩
  by_contra hno
  push_neg at hno
  have hcop : Nat.Coprime (t - 1) u :=
    Nat.coprime_of_dvd fun k hk hk1 hku => hno k hk hku hk1
  have htwo : (2 : ZMod t) ≠ 0 := fun h => by
    have h2 : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (6 * u) + 1) t).mpr hd
  push_cast at h0
  have hpow : (2 : ZMod t) ^ (12 * u) = 1 := by
    rw [show 12 * u = 6 * u * 2 by ring, pow_mul, eq_neg_of_add_eq_zero_left h0]
    ring
  have hord : orderOf (2 : ZMod t) ∣ 12 * u := orderOf_dvd_of_pow_eq_one hpow
  have hcard : orderOf (2 : ZMod t) ∣ t - 1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hcop' : Nat.Coprime (orderOf (2 : ZMod t)) u := Nat.Coprime.coprime_dvd_left hcard hcop
  have h12 : orderOf (2 : ZMod t) ∣ 12 := Nat.Coprime.dvd_of_dvd_mul_right hcop' hord
  have hpow12 : (2 : ZMod t) ^ 12 = 1 := orderOf_dvd_iff_pow_eq_one.mp h12
  have hz0 : ((3 ^ 2 * 5 * 7 * 13 : ℕ) : ZMod t) = 0 := by
    push_cast
    linear_combination hpow12
  have h4095 : t ∣ 3 ^ 2 * 5 * 7 * 13 := (ZMod.natCast_eq_zero_iff _ _).mp hz0
  have hsmall : t ≤ 13 := by
    rcases (Nat.Prime.dvd_mul ht).mp h4095 with h | h
    · rcases (Nat.Prime.dvd_mul ht).mp h with h | h
      · rcases (Nat.Prime.dvd_mul ht).mp h with h | h
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
      · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h
  omega

theorem seed_mod_sixteen {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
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
/-- The supplier chain above r ends at a seed prime t. -/
theorem chain_cases {n z q r u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz7 : 7 ≤ z) (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 8 = 0) (ha : padicValNat 2 n % 4 = 2)
    (hau : padicValNat 2 n = 6 * u) (hqmin : 1777 ≤ q)
    (hr : r.Prime) (hrz : r ≠ z) (hrn : r ∣ n) (hqr : 2 * q ≤ r + 1) :
    ∃ t : ℕ, t.Prime ∧ t ≠ z ∧ t ∣ n ∧ 2 * q ≤ t + 1 ∧ t % 3 = 1 ∧
      ((t % 4 = 1 ∧ t ∣ 2 ^ padicValNat 2 n + 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p ∣ t - 1) ∨
       (t % 16 = 1 ∧ t ∣ 1 + z ^ n.factorization z)) := by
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
  have hrP := mem r hr (by omega) hrz hrn
  obtain ⟨t, htP, hrt, hseed⟩ := chain_top hP balance _ r hrP rfl
  obtain ⟨htp, ht2⟩ := hP t htP
  obtain ⟨-, -, -, only3⟩ := setup5 hP hz hz7 balance ha
  have ht3 : t % 3 = 1 := by
    have h1 : ¬ 3 ∣ t + 1 := fun h => by
      have := only3 t htP h
      omega
    have h2 : ¬ 3 ∣ t := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three htp).mp h
      omega
    omega
  refine ⟨t, htp, ne_z htP, dvd_n htP, by omega, ht3, ?_⟩
  rcases hseed with hbinary | hrepeated
  · have hmod := mod_four_of_dvd_one_add_pow_even htp ht2 haeven
      (by simpa only [add_comm] using hbinary)
    have hb6 : t ∣ 2 ^ (6 * u) + 1 := by rw [← hau]; exact hbinary
    exact Or.inl ⟨hmod, hbinary, binary_witness htp (by omega) hb6⟩
  · exact Or.inr ⟨seed_mod_sixteen htp ht2 he hrepeated, hrepeated⟩

/-- The supplier chain of q ends at a prime t of the binary seed. -/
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
    (z = 13 ∨ (z = 17 ∧ q = 34543) ∨ (z = 71 ∧ q = 36067) ∨ 39877 ≤ q) →
    ∀ t : ℕ, t.Prime → t ≠ z → t ∣ n → 2 * q ≤ t + 1 → t % 3 = 1 → t % 4 = 1 →
    t ∣ 2 ^ padicValNat 2 n + 1 → (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p ∣ t - 1) →
    padicValNat 2 n ≤ A

/-- The supplier chain of q ends at a prime t of the repeated-prime seed. -/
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
    (z = 13 ∨ (z = 17 ∧ q = 34543) ∨ (z = 71 ∧ q = 36067) ∨ 39877 ≤ q) →
    ∀ t : ℕ, t.Prime → t ≠ z → t ∣ n → 2 * q ≤ t + 1 → t % 3 = 1 → t % 16 = 1 →
    t ∣ 1 + z ^ n.factorization z → padicValNat 2 n ≤ A

theorem listed_ge_seven {z : ℕ}
    (hz : z ∈ ([11, 13, 17, 19, 23, 41, 53, 71, 79, 83, 97, 139, 157] : List ℕ)) : 7 ≤ z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
    q hq hqz hqn hq127 hqmin hq3 hclass hsupplier
  obtain ⟨r, hr, hrz, hrn, -, hqr⟩ := hsupplier
  obtain ⟨t, htp, htz, htn, hqt, ht3, hseed⟩ :=
    chain_cases hn hz (listed_ge_seven hzlist) uniq he ha hau hqmin hr hrz hrn hqr
  rcases hseed with ⟨ht4, hbinary, hwit⟩ | ⟨ht16, hrepeated⟩
  · exact (hB n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
      q hq hqz hqn hq127 hqmin hq3 hclass t htp htz htn hqt ht3 ht4 hbinary hwit).trans
      (le_max_left _ _)
  · exact (hC n hn z hz hzlist h127 clauses uniq he ha h20 h28 h3 h5 h7 h13 u hu hau huprime hn13
      q hq hqz hqn hq127 hqmin hq3 hclass t htp htz htn hqt ht3 ht16 hrepeated).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H2_R1_H3_R1
