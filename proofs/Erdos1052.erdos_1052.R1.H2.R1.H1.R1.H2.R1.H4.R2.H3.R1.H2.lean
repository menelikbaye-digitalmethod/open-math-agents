import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
import Mathlib.FieldTheory.Finite.Basic

/-!
The high-divisibility argument uses `core_shift_primes` from @PianothShaveck's
merged reduction. The repeated-17 case reuses the checked `Erdos1052LevelTwoNoEleven`
estimate and the path and balance lemmas from the merged ancestors.
-/

/-
# The core-17 obstruction without a simple 11

A simple 3-supplier other than 11 has weight at most the modified weight
of 23. The case 29 forces 5, while the other suppliers are at least 41.
The path bound and the sharper core-17 leaf bound then give abundance
strictly below two.
-/

namespace Erdos1052WT2NoEleven

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti B_nonneg facts fiber_bound kernel_balance_one master_gen mersenne_bound
   one_add_le_B prime_dvd_prime_pow zleaf_bound zleaf_form)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private def weight (q : ℕ) : ℚ :=
  if q = 3 then (4/3) * ((24/23) * B 229)
  else if q = 7 then 64/51
  else if q = 13 then 56/51
  else if q = 23 then (24/23) * B 229
  else if q = 31 then 256/243
  else if q = 61 then 248/243
  else if q = 127 then 256/253
  else B q

private theorem weightBounds {q : ℕ} (hq : q.Prime) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ B q := by
  by_cases h : q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 23 ∨ q = 31 ∨ q = 61 ∨ q = 127
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, B]
  · push Not at h
    simp only [weight, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, if_false, le_refl, and_true]
    exact one_add_le_B hq.two_le

private theorem supplierSeven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 7 ∣ p + 1) :
    p = 13 ∨ 27 ≤ p := by
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  omega

private theorem supplierThirteen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 13 ∣ p + 1) :
    103 ≤ p := by
  by_contra! hb
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 25 ∨ p = 51 ∨ p = 77 := by omega
  rcases hex with rfl | rfl | rfl <;> norm_num at hp

private theorem supplierTwentyThree {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 23 ∣ p + 1) :
    p = 137 ∨ 229 ≤ p := by
  by_contra! hb
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 45 ∨ p = 91 ∨ p = 183 := by omega
  rcases hex with rfl | rfl | rfl <;> norm_num at hp

private theorem supplierThirtyOne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 31 ∣ p + 1) :
    p = 61 ∨ 123 ≤ p := by
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  omega

private theorem supplierSixtyOne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 61 ∣ p + 1) :
    487 ≤ p := by
  by_contra! hb
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 121 ∨ p = 243 ∨ p = 365 := by omega
  rcases hex with rfl | rfl | rfl <;> norm_num at hp

private theorem supplierOneTwentySeven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 127 ∣ p + 1) :
    507 ≤ p := by
  by_contra! hb
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 253 := by omega
  rw [hex] at hp
  norm_num at hp

private theorem supplierThree {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (hp11 : p ≠ 11) (hp17 : p ≠ 17) (hp29 : p ≠ 29) (hd : 3 ∣ p + 1) :
    p = 23 ∨ 41 ≤ p := by
  by_contra! hb
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hmin := hp.two_le
  have hex : p = 35 := by omega
  rw [hex] at hp
  norm_num at hp

private theorem weightStep {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P) (h11 : 11 ∉ P) (h17 : 17 ∉ P)
    (step5 : ∀ p ∈ P, 5 ∣ p + 1 → 5 ∈ P)
    (unique3 : ∀ p ∈ P, ∀ q ∈ P, 3 ∣ p + 1 → 3 ∣ q + 1 → p = q)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p + 1)
    (hcw : weight c ≠ B c) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  obtain ⟨hpp, hp2⟩ := hP p hp
  have scaled {u c' : ℕ} (hu : 2 ≤ u) (hle : u ≤ p) :
      (1 + 1 / (c' : ℚ)) * weight p ≤ (1 + 1 / (c' : ℚ)) * B u :=
    mul_le_mul_of_nonneg_left ((weightBounds hpp).2.trans (B_anti hu hle)) (by positivity)
  have special : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 23 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
    by_contra! h
    exact hcw (by simp [weight, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2])
  rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h29 : p ≠ 29 := fun h => h5 (step5 p hp (h.symm ▸ (by decide : 5 ∣ 29 + 1)))
    rcases supplierThree hpp hp2 (fun h => h5 (h ▸ hp)) (fun h => h11 (h ▸ hp))
      (fun h => h17 (h ▸ hp)) h29 hd with rfl | hlarge
    · norm_num [weight, B]
    · exact (scaled (c' := 3) (by decide) hlarge).trans (by norm_num [weight, B])
  · rcases supplierSeven hpp hp2 hd with rfl | hlarge
    · norm_num [weight, B]
    · exact (scaled (c' := 7) (by decide) hlarge).trans (by norm_num [weight, B])
  · exact (scaled (c' := 13) (by decide) (supplierThirteen hpp hp2 hd)).trans
      (by norm_num [weight, B])
  · rcases supplierTwentyThree hpp hp2 hd with rfl | hlarge
    · exact ((by decide : 137 ≠ 23) (unique3 137 hp 23 hc (by decide) (by decide))).elim
    · exact (scaled (c' := 23) (by decide) hlarge).trans (by norm_num [weight, B])
  · rcases supplierThirtyOne hpp hp2 hd with rfl | hlarge
    · norm_num [weight, B]
    · exact (scaled (c' := 31) (by decide) hlarge).trans (by norm_num [weight, B])
  · exact (scaled (c' := 61) (by decide) (supplierSixtyOne hpp hp2 hd)).trans
      (by norm_num [weight, B])
  · exact (scaled (c' := 127) (by decide) (supplierOneTwentySeven hpp hp2 hd)).trans
      (by norm_num [weight, B])

private theorem leavesSeventeen {L : Finset ℕ}
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ L, B q ≤ (289/286) * ((68/66) * (136/134)) := by
  classical
  let U := L.filter (fun q => 17 ^ 2 ∣ q + 1)
  let T := L.filter (fun q => ¬ 17 ^ 2 ∣ q + 1)
  have hU : ∏ q ∈ U, B q ≤ 289/286 := by
    have h := zleaf_bound (z := 17) (by decide) 2 (by decide) U (by
      intro q hq
      obtain ⟨hqL, hd⟩ := mem_filter.mp hq
      obtain ⟨_, k, j, hk, hj, hshape⟩ := hL q hqL
      refine ⟨k,j,hk,?_,hshape⟩
      by_contra! hlt
      have h1 : j = 1 := by omega
      rw [hshape, h1, pow_one, pow_two] at hd
      have hdiv : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by decide) hd
      exact (by decide : ¬ 17 ∣ 2) ((by decide : Nat.Prime 17).dvd_of_dvd_pow hdiv))
    norm_num [B] at h ⊢
    exact h
  have hT : ∏ q ∈ T.erase 67, B q ≤ 136/134 := by
    have h := fiber_bound (u := 136) (by decide) (T.erase 67) (by
      intro q hq
      obtain ⟨hne,hqT⟩ := mem_erase.mp hq
      obtain ⟨hqL, hnd⟩ := mem_filter.mp hqT
      obtain ⟨hp,k,j,hk,hj,hshape⟩ := hL q hqL
      have hj1 : j = 1 := by
        by_contra h
        apply hnd
        rw [hshape]
        exact (pow_dvd_pow 17 (by omega)).mul_left _
      rw [hj1, pow_one] at hshape
      have hk4 : 4 ≤ k := by
        by_contra! hlt
        interval_cases k <;> norm_num at hshape
        · have he : q = 33 := by omega
          rw [he] at hp
          norm_num at hp
        · exact hne (by omega)
        · have he : q = 135 := by omega
          rw [he] at hp
          norm_num at hp
      refine ⟨k - 3, by omega, ?_⟩
      calc
        q + 1 = 2 ^ k * 17 := hshape
        _ = 2 ^ ((k - 3) + 3) * 17 := congrArg (fun l : ℕ => 2 ^ l * 17) (by omega)
        _ = 2 ^ (k - 3) * 136 := by rw [pow_add]; ring)
    norm_num [B] at h ⊢
    exact h
  have hT' : ∏ q ∈ T, B q ≤ (68/66) * (136/134) := by
    by_cases h67 : 67 ∈ T
    · rw [← mul_prod_erase T B h67]
      rw [show B 67 = 68/66 by norm_num [B]]
      exact mul_le_mul_of_nonneg_left hT (by norm_num)
    · rw [Finset.erase_eq_of_notMem h67] at hT
      exact hT.trans (by norm_num)
  have hn : 0 ≤ ∏ q ∈ T, B q := Finset.prod_nonneg fun q hq =>
    B_nonneg (hL q (mem_filter.mp hq).1).1.one_lt.le
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 17 ^ 2 ∣ q + 1) B]
  exact mul_le_mul hU hT' hn (by norm_num)

/-- At core 17, a large 2-exponent without 5 forces 11 to be simple. -/
theorem eleven_missing_impossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 2 ≤ e) (h5 : 5 ∉ P) (h11 : 11 ∉ P) (h17 : 17 ∉ P) : False := by
  classical
  have hz : Nat.Prime 17 := by decide
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨step, _, unique, _⟩ := facts hP hK E
  have step5 := step 5 (by decide) (by decide) (by decide)
  have unique3 := unique 3 (by decide) (by decide) (by decide)
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen (N := {17}) hP hK (by positivity) E weight
    (fun q hq => weightBounds (hP q hq).1)
    (fun p hp c hc hd _ hw => weightStep hP h5 h11 h17 step5 unique3 hp hc hd hw)
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < weight q := by
    have h := (weightBounds (hP q (hLP hq)).1).1
    exact lt_of_lt_of_le (by positivity) h
  have hM : ∏ q ∈ M, weight q ≤
      ((4/3) * ((24/23) * B 229) * (64/51) * (256/243) * (256/253)) * (2048/2047) := by
    have hh := mersenne_bound weight M
      (fun q hq => (hP q (hLP (mem_filter.mp hq).1)).1)
      (fun q hq => (mem_filter.mp hq).2)
      (fun q hq => ⟨hpos q (mem_filter.mp hq).1, (weightBounds (hP q (hLP (mem_filter.mp hq).1)).1).2⟩)
      (by norm_num [weight,B])
    norm_num [weight, B] at hh ⊢
    exact hh
  have hZ : ∏ q ∈ Z, weight q ≤ (289/286) * ((68/66) * (136/134)) := by
    have hzShape : ∀ q ∈ Z, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j := by
      intro q hq
      obtain ⟨hqL, hnm⟩ := mem_filter.mp hq
      obtain ⟨hqP, hq2⟩ := hP q (hLP hqL)
      exact ⟨hqP, zleaf_form hz (by decide) hqP hq2 (hleaf q hqL) hnm⟩
    exact (Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le)
      (fun q hq => (weightBounds (hzShape q hq).1).2)).trans (leavesSeventeen hzShape)
  have hSplit : ∏ q ∈ L, weight q = (∏ q ∈ M, weight q) * ∏ q ∈ Z, weight q :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) weight).symm
  rw [hSplit] at hmain
  have hmCap : 1 + 1 / (2 : ℚ)^m ≤ 1 + 1 / (2 : ℚ)^20 := by
    gcongr
    norm_num
  have heCap : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) ≤ 290 / 289 := by
    have hpow : (17 : ℚ) ^ 2 ≤ (17 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    norm_num at hpow ⊢
    linarith
  have hCore0 : 0 ≤ ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) := by positivity
  have hM0 : 0 ≤ ∏ q ∈ M, weight q := Finset.prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le
  have hZ0 : 0 ≤ ∏ q ∈ Z, weight q := Finset.prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le
  have heqBound := mul_le_mul hmCap heCap hCore0 (by positivity)
  have hleafBound := mul_le_mul hM hZ hZ0 (hM0.trans hM)
  have hcap := hmain.trans (mul_le_mul heqBound hleafBound (mul_nonneg hM0 hZ0) (by positivity))
  norm_num [B] at hcap

/-- The obstruction stated for a unitary perfect number. -/
theorem no_five_no_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hm : 20 ≤ padicValNat 2 n) (h5 : ¬ 5 ∣ n) (h11 : ¬ 11 ∣ n) : False := by
  obtain ⟨h17, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 17 := by decide
  have h17mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, h17, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17mem (by decide) hs
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 17).mpr rfl).2.2
  have hd {p : ℕ} (hp : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))) :
      p ∣ n := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  exact eleven_missing_impossible hP E (by simpa only [Nat.factorization_def n Nat.prime_two] using hm)
    he (fun hp => h5 (hd hp)) (fun hp => h11 (hd hp)) (by simp)

end Erdos1052WT2NoEleven

namespace Erdos1052BadCoreSeed

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_prime_mod3 facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1 (core_shift_primes)

/-- A seed divisor has a multiplicative order constrained by the exponent's two-part. -/
private theorem seed_dvd_pred {p b e j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 2 ^ j ∣ e) (hd : p ∣ b ^ e + 1) : 2 ^ (j + 1) ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := he
  have hcast := (ZMod.natCast_eq_zero_iff (b ^ e + 1) p).mpr hd
  push_cast at hcast
  let x : ZMod p := (b : ZMod p) ^ u
  have hx : x ^ 2 ^ j = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm, ← hu]
    exact eq_neg_of_add_eq_zero_left hcast
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have ht : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp ht
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp.ne_one)
  have hx0 : x ≠ 0 := by
    contrapose! hx
    simp [hx]
  have ho : orderOf x = 2 ^ (j + 1) := by
    apply orderOf_eq_prime_pow
    · rwa [hx]
    · rw [pow_succ, pow_mul, hx]
      norm_num
  rw [← ho]
  exact ZMod.orderOf_dvd_card_sub_one hx0

private theorem even_seed_mod_three {m : ℕ} (hm : 2 ∣ m) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨u, hu⟩ := hm
  rw [hu, pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num

private theorem high_seed_blocks_core {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz3 : z ≠ 3) (hz31 : z ≤ 31)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (hdiv : 2 ^ 20 ∣ m)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ 1 + z ^ e) (hqm : q % 3 ≠ 1) : False := by
  have hEven := (by decide : 2 ∣ 2 ^ 20).trans hdiv
  obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3 _ (even_seed_mod_three hEven)
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have h₂ : 2 ∣ (2 : ℕ) ^ m := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h₂).mp hpd)
  have horder : 2 ^ 21 ∣ p - 1 := seed_dvd_pred hp hp2 hdiv hpd
  have hpbig := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) horder
  have hpz : p ∉ ({z} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    norm_num at hpbig
    omega
  have hpP := (facts hP (prime_dvd_prime_pow (e := e) hz) E).2.1 p hp hp2 hpz hpd
  exact hqm (core_shift_primes hP hz hz3 E (Or.inr ⟨p, hpP, hpd, by omega⟩) q hq hq2 hqd)

private theorem repeated_seventeen_no_five_no_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (he : 4 ∣ n.factorization 17)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ 1 + 17 ^ n.factorization 17)
    (hqm : q % 3 ≠ 1) : (¬ 5 ∣ n) ∧ (¬ 11 ∣ n) := by
  have h17Prime : Nat.Prime 17 := by decide
  obtain ⟨h17, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hn0 := hn.2.ne'
  have h17F := Nat.mem_primeFactors.mpr ⟨h17Prime, h17, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17F (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have horder : 8 ∣ q - 1 := seed_dvd_pred (b := 17) (j := 2) hq hq2 he (by rwa [Nat.add_comm])
  have hneq (r : ℕ) (hr : ¬ 8 ∣ r - 1) : q ≠ r := fun h => hr (h ▸ horder)
  have hq3 := hneq 3 (by decide)
  have hq5 := hneq 5 (by decide)
  have hq11 := hneq 11 (by decide)
  have hq17 : q ≠ 17 := by
    intro h
    subst q
    have hpos : 0 < n.factorization 17 := h17Prime.factorization_pos_of_dvd hn0 h17
    have hd : 17 ∣ (17 : ℕ) ^ n.factorization 17 := dvd_pow_self 17 hpos.ne'
    exact h17Prime.not_dvd_one (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hqd hd)
  have hq0 : q % 3 ≠ 0 := fun h =>
    hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hq3shift : 3 ∣ q + 1 := by omega
  obtain ⟨_, _, uniqu, _, _, _, source, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 17) h17Prime) E
  have hqP : q ∈ P := source q hq hq2 (by simpa using hq17) hqd
  have noOther {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17)
      (h3r : 3 ∣ r + 1) (hqr : q ≠ r) : ¬ r ∣ n := by
    intro hrd
    have hrP : r ∈ P := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr2,
        Nat.mem_primeFactors.mpr ⟨hr, hrd, hn0⟩⟩, by simpa using hr17⟩
    exact hqr (uniqu 3 (by decide) (by decide) (by decide) q hqP r hrP hq3shift h3r)
  exact ⟨noOther (by decide) (by decide) (by decide) (by decide) hq5,
    noOther (by decide) (by decide) (by decide) (by decide) hq11⟩

end Erdos1052BadCoreSeed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.H2 := by
  refine ⟨12, ?_⟩
  intro n hn z hzset hs _ _ _ _ _ _ _ _ _ _ _ _ hbad hcases
  by_contra! hbig
  obtain ⟨q, hq, hq2, hqd, hqm⟩ := hbad
  rcases hcases with ⟨rfl, he, ha4⟩ | hhigh
  · have hm : 20 ≤ padicValNat 2 n := by omega
    obtain ⟨h5, h11⟩ := Erdos1052BadCoreSeed.repeated_seventeen_no_five_no_eleven
      hn hs he hq hq2 hqd hqm
    exact Erdos1052WT2NoEleven.no_five_no_eleven hn hs hm h5 h11
  · classical
    have hm : 20 ≤ padicValNat 2 n :=
      (by decide : 20 ≤ 2 ^ 20).trans (Nat.le_of_dvd (by omega) hhigh)
    have hzlist : z = 7 ∨ z = 11 ∨ z = 17 ∨ z = 19 ∨ z = 31 := by simpa using hzset
    have hz : z.Prime := ((hs z).mpr rfl).1
    have hz2 : z ≠ 2 := by omega
    obtain ⟨hzn, hsimple⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs
    obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) hz2 hsimple
    rw [Nat.factorization_def n Nat.prime_two] at E
    exact Erdos1052BadCoreSeed.high_seed_blocks_core hP hz (by omega) (by omega) E hm hhigh hq hq2 hqd hqm
