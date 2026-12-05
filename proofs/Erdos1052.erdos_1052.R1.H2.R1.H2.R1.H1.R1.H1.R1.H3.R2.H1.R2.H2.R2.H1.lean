import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2
import Mathlib.FieldTheory.Finite.Basic

/-!
Small binary-seed witnesses in the 64 modulo 128 case of Erdős #1052.
The exponent sieve, repeated root lemma and cofactor count are from PR 40260.
The 34-row census, three-factor covers and four-prime classification are for
the fixed-witness branch. Two divisor hints come from the FactorDB entries for
2^4672+1 and 2^8384+1. Their values are certified by products and coprimality.
-/

namespace SeedCoverSource

-- The Lucas certificate below is from the merged reduction by @adammcarter.

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem neg_one_of_dvd {z a : ℕ} (hd : z ∣ 2 ^ a + 1) : (2 : ZMod z) ^ a = -1 := by
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem neg_one_ne_one {z : ℕ} (hz : 2 < z) : (-1 : ZMod z) ≠ 1 := by
  intro h
  have e5 : (2 : ZMod z) = 0 := by linear_combination -h
  have h2 : ((2 : ℕ) : ZMod z) = 0 := by exact_mod_cast e5
  have h3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 z).mp h2)
  omega

-- If 2^(c t) = 1 mod z with t odd, then z does not divide 2^a + 1 for any multiple a of c.
theorem no_div {z a c t : ℕ} (hz : 2 < z) (ht : Odd t) (h1 : (2 ^ c) ^ t % z = 1) (hc : c ∣ a)
    (hd : z ∣ 2 ^ a + 1) : False := by
  obtain ⟨k, rfl⟩ := hc
  have e1 := neg_one_of_dvd hd
  have e2 : ((2 : ZMod z) ^ c) ^ t = 1 := by
    have h0 : (((2 ^ c) ^ t : ℕ) : ZMod z) = ((1 : ℕ) : ZMod z) := by
      rw [ZMod.natCast_eq_natCast_iff']
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    push_cast at h0
    exact h0
  have e3 : ((2 : ZMod z) ^ (c * k)) ^ t = -1 := by rw [e1, ht.neg_one_pow]
  have e4 : ((2 : ZMod z) ^ (c * k)) ^ t = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, e2, one_pow]
  exact neg_one_ne_one hz (e3.symm.trans e4)

-- A prime z dividing 2^a + 1 with 64 | a is 1 mod 128 (the order of 2^(a/64) mod z is 128).

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

-- The primes that are 257 mod 384 between 2100 and 25000.



-- Isolate one factor of the admissibility product and clear its denominator.
lemma kernel_pointwise_budget {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hOne (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).2
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hsub : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have hle : f p ≤ ∏ w ∈ S, f w := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun w hw ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hOne w (hsub hw)))
      (fun w hw _ ↦ hOne w hw)
  have h := hle.trans hupper
  change ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card) ≤ 2101 / 2097 at h
  exact_mod_cast (show 2101 * (S.card : ℚ) + 6299 ≤ 4 * p by
    linarith only [(div_le_iff₀ (hden p hp)).mp h])

-- A small factor of 2^192+1 rules out every multiple of 3 in this branch.
lemma exponent_not_multiple_of_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128 = 64) (h769 : ¬ 769 ∣ n) :
    ¬ 3 ∣ padicValNat 2 n := by
  intro h3
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, h.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun p ↦ 1 + p ^ n.factorization p) hmem
  rw [prod_eq_two_mul h, Nat.factorization_def n Nat.prime_two, add_comm] at hprod
  have he : padicValNat 2 n = 192 * (2 * (a / 384) + 1) := by dsimp [a]; omega
  have hd : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [he]
    exact (by decide : 769 ∣ 2 ^ 192 + 1).trans (odd_mult ⟨a / 384, rfl⟩)
  exact h769 (((show Nat.Prime 769 by norm_num).dvd_mul.mp (hd.trans hprod)).resolve_left (by decide))

-- An odd multiple of 832 forces three different repeated primes that are 2 mod 3.
-- The known repeated prime 137089 or 274177 then exceeds the budget at 3329.
set_option maxRecDepth 4096 in
lemma exponent_not_multiple_of_thirteen {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hb : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) : ¬ 13 ∣ padicValNat 2 n := by
  intro h13
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨_, seed, uniqueParent, _⟩ := facts hP hK E
  have small (x : ℕ) (hx : x < 128) : x ∉ S := fun hxS ↦ (not_le.mpr hx) (hz x hxS).1
  have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, small 5 (by decide)⟩
  have he : padicValNat 2 n = 832 * (2 * (a / 1664) + 1) := by dsimp [a]; omega
  have hseed : 2 ^ 832 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [he]
    exact odd_mult ⟨a / 1664, rfl⟩
  have repeatedFactor (p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ 832 + 1) (hm : p % 3 = 2) : p ∈ S := by
    have ne2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ (2 : ℕ) ∣ 2 ^ 832 + 1) hd
    have ne5 : p ≠ 5 := by rintro rfl; exact (by decide : ¬ (5 : ℕ) ∣ 2 ^ 832 + 1) hd
    by_contra hs
    have hpP := seed p hp ne2 hs (hd.trans hseed)
    exact ne5 (uniqueParent 3 (by decide) (by decide) (small 3 (by decide))
      p hpP 5 h5P (by omega) (by decide))
  let F : ℕ := 2 ^ 64 + 1
  let C : ℕ := (2 ^ 832 + 1) / F / 3329
  obtain ⟨q, hq, hqF, hqm⟩ := exists_prime_mod3 F (by dsimp only [C, F]; decide)
  obtain ⟨r, hr, hrC, hrm⟩ := exists_prime_mod3 C (by dsimp only [C, F]; decide)
  have qS := repeatedFactor q hq (hqF.trans (by dsimp only [C, F]; decide : F ∣ 2 ^ 832 + 1)) hqm
  have rS := repeatedFactor r hr (hrC.trans (by dsimp only [C, F]; decide : C ∣ 2 ^ 832 + 1)) hrm
  have tS := repeatedFactor 3329 (by norm_num) (by decide) (by decide)
  have qr : q ≠ r := fun eq ↦ hq.ne_one (Nat.eq_one_of_dvd_coprimes
    (by dsimp only [C, F]; decide : F.Coprime C) hqF (eq ▸ hrC))
  have qt : q ≠ 3329 := by rintro rfl; exact (by dsimp only [C, F]; decide : ¬ 3329 ∣ F) hqF
  have rt : r ≠ 3329 := by rintro rfl; exact (by dsimp only [C, F]; decide : ¬ 3329 ∣ C) hrC
  obtain ⟨b, bS, bm⟩ : ∃ b ∈ S, b % 3 = 1 := by
    rcases hb with hd | hd
    · exact ⟨274177, (hS _).mpr ⟨by norm_num, by decide, hd⟩, by decide⟩
    · exact ⟨137089, (hS _).mpr ⟨by norm_num, by decide, hd⟩, by decide⟩
  have qb : q ≠ b := by omega
  have rb : r ≠ b := by omega
  have tb : 3329 ≠ b := by omega
  have hsub : ({q, r, 3329, b} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro qS ⟨rS, tS, bS⟩
  have hn := Finset.card_le_card hsub
  have hfour : ({q, r, 3329, b} : Finset ℕ).card = 4 := by simp [qr, qt, rt, qb, rb, tb]
  have hbudget := kernel_pointwise_budget tS (fun z hzs ↦ (hz z hzs).2) hupper
  omega




lemma repeated_of_seed_mod_three {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ padicValNat 2 n + 1) (hm : p % 3 = 2) : p ∈ S := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨_, seed, uniqueParent, _⟩ := facts hP hK E
  have small (x : ℕ) (hx : x < 128) : x ∉ S := fun hxS ↦ (not_le.mpr hx) (hz x hxS)
  have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, small 5 (by decide)⟩
  have ne2 : p ≠ 2 := by
    rintro rfl
    have he : 0 < padicValNat 2 n := by omega
    have heven := dvd_pow_self 2 he.ne'
    omega
  have ne5 : p ≠ 5 := by
    rintro rfl
    exact no_div (c := 4) (t := 1) (by decide) (by decide) (by decide) (by omega) hd
  by_contra hs
  exact ne5 (uniqueParent 3 (by decide) (by decide) (small 3 (by decide))
    p (seed p hp ne2 hs hd) 5 h5P (by omega) (by decide))

lemma kernel_subset_budget {S T : Finset ℕ} {k : ℕ} (hT : T ⊆ S) (hk : k ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ≤ 2101 / 2097 := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card)
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hk' : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have hone (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).mpr
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  refine le_trans (b := ∏ z ∈ T, f z) (Finset.prod_le_prod ?_ ?_) ?_
  · intro z hzT
    exact div_nonneg (by positivity) (by linarith only [hden z (hT hzT), hk'])
  · intro z hzT
    exact div_le_div_of_nonneg_left (by positivity) (hden z (hT hzT)) (by linarith)
  exact (Finset.prod_le_prod_of_subset_of_one_le (f := f) hT
    (fun z hzt ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hone z (hT hzt)))
    (fun z hzs _ ↦ hone z hzs)).trans hupper

-- Pairwise coprime divisors each equal to 2 modulo 3 require different prime factors.
lemma cofactor_count {k a b : ℕ} {S : Finset ℕ} (D : Fin k → ℕ)
    (hmod : ∀ i, D i % 3 = 2) (hcop : ∀ i j, i ≠ j → (D i).Coprime (D j))
    (hdiv : ∀ i, D i ∣ 2 ^ a + 1)
    (hforced : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hbS : b ∈ S) (hbm : b % 3 = 1) : k + 1 ≤ S.card := by
  classical
  choose q hq hqd hqm using fun i ↦ exists_prime_mod3 (D i) (hmod i)
  have hinj : Function.Injective q := by
    intro i j he
    by_contra hne
    exact (hq i).ne_one (Nat.eq_one_of_dvd_coprimes (hcop i j hne) (hqd i) (he ▸ hqd j))
  have hmem : ∀ i, q i ∈ S.erase b := by
    intro i
    have hdiff : q i ≠ b := fun he ↦ by have hm := hqm i; rw [he, hbm] at hm; contradiction
    exact Finset.mem_erase.mpr ⟨hdiff, hforced _ (hq i) ((hqd i).trans (hdiv i)) (hqm i)⟩
  have hle := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S.erase b) q
    (fun i _ ↦ hmem i) hinj.injOn
  simpa [Finset.card_erase_of_mem hbS, Nat.le_sub_one_iff_lt (Finset.card_pos.mpr ⟨b, hbS⟩)] using hle

set_option maxRecDepth 4096 in
lemma exponent_not_multiple_of_713 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hb : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) : ¬ 713 ∣ padicValNat 2 n := by
  intro h713
  let a := padicValNat 2 n
  have he23 : a = 1472 * (2 * (a / 2944) + 1) := by dsimp [a]; omega
  have he31 : a = 1984 * (2 * (a / 3968) + 1) := by dsimp [a]; omega
  have seed23 : 2 ^ 1472 + 1 ∣ 2 ^ a + 1 := he23 ▸ odd_mult (c := 1472) ⟨a / 2944, rfl⟩
  have seed31 : 2 ^ 1984 + 1 ∣ 2 ^ a + 1 := he31 ▸ odd_mult (c := 1984) ⟨a / 3968, rfl⟩
  let F : ℕ := 2 ^ 64 + 1
  let D : Fin 5 → ℕ := ![F, 11777, (2 ^ 1472 + 1) / F / 11777, 7937, (2 ^ 1984 + 1) / F / 7937]
  have hmod : ∀ i, D i % 3 = 2 := by dsimp only [D, F]; decide
  have hcop : ∀ i j, i ≠ j → (D i).Coprime (D j) := by dsimp only [D, F]; decide
  have hdiv : ∀ i, D i ∣ 2 ^ a + 1 := by
    have hn : ∀ i, D i ∣ 2 ^ 1472 + 1 ∨ D i ∣ 2 ^ 1984 + 1 := by dsimp only [D, F]; decide
    intro i
    exact (hn i).elim (fun hd ↦ hd.trans seed23) (fun hd ↦ hd.trans seed31)
  have hforced (p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hm : p % 3 = 2) : p ∈ S :=
    repeated_of_seed_mod_three h hS (fun z zS ↦ (hz z zS).1) ha h5 hp hd hm
  have s23 := hforced 11777 (by norm_num) ((by decide : 11777 ∣ 2 ^ 1472 + 1).trans seed23) (by decide)
  have s31 := hforced 7937 (by norm_num) ((by decide : 7937 ∣ 2 ^ 1984 + 1).trans seed31) (by decide)
  obtain ⟨b, bS, bval⟩ : ∃ b ∈ S, b = 137089 ∨ b = 274177 := by
    rcases hb with hd | hd
    · exact ⟨274177, (hS _).mpr ⟨by norm_num, by decide, hd⟩, Or.inr rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨by norm_num, by decide, hd⟩, Or.inl rfl⟩
  have bm : b % 3 = 1 := bval.elim (fun e ↦ e ▸ (by decide)) (fun e ↦ e ▸ (by decide))
  have hc := cofactor_count D hmod hcop hdiv hforced bS bm
  have hsub : ({7937, 11777, b} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro s31 ⟨s23, bS⟩
  have hBudget := kernel_subset_budget hsub hc (fun z zS ↦ (hz z zS).2) hupper
  rcases bval with rfl | rfl <;> norm_num [Finset.prod_insert] at hBudget



theorem exponent_sieve {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hb : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) :
    Nat.Coprime (padicValNat 2 n) 39 ∧ ¬ 713 ∣ padicValNat 2 n := by
  have h769 : ¬ 769 ∣ n := by
    intro hd
    have hcases := hsmall 769 (by norm_num) hd (by decide)
    omega
  have h3 := exponent_not_multiple_of_three h ha h769
  have h13 := exponent_not_multiple_of_thirteen h hS hz hupper ha h5 hb
  refine ⟨?_, exponent_not_multiple_of_713 h hS hz hupper ha h5 hb⟩
  rw [show 39 = 3 * 13 by decide, Nat.coprime_mul_iff_right]
  exact ⟨((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).symm,
    ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr h13).symm⟩


end SeedCoverSource

namespace SeedCover

def certs : List (ℕ × ℕ × ℕ) := [(7937,31,7937),
  (11777,23,11777),
  (14081,55,14081),
  (40193,157,40193),
  (46337,181,46337),
  (57089,223,57089),
  (60161,235,60161),
  (75521,59,75521),
  (84737,331,84737),
  (91393,119,544001),
  (98561,77,98561),
  (100609,131,6068865931574273),
  (107777,421,107777),
  (110849,433,110849),
  (112129,73,614474825934377581189889),
  (113921,445,113921),
  (119297,233,119297),
  (128257,167,1496321),
  (129281,505,129281),
  (130817,511,130817),
  (134401,175,286721),
  (138497,541,138497),
  (143873,281,143873),
  (158209,103,184577),
  (168193,73,614474825934377581189889),
  (169217,661,169217),
  (174337,227,7787009),
  (176129,43,176129),
  (184577,103,184577),
  (193793,757,193793),
  (224513,877,224513),
  (239873,937,239873),
  (240641,235,60161),
  (244481,191,244481)]

def hits (r d : ℕ) : Bool := certs.any (fun t => t.1 == r && d % t.2.1 == 0)

def admissible (k d : ℕ) : Bool :=
  d != 0 && k % d == 0 && d % 2 == 1 && d % 3 != 0 && d % 13 != 0 && d % 713 != 0 &&
    (2^(64*d)+1) % (128*k+1) == 0


def remaining (d : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (1953/d+1), if hits (128*(d*j)+1) d then 1 else 128*(d*j)+1

def oddOK (d : ℕ) : Bool :=
  d%2==1 && d%3!=0 && d%13!=0 && d%713!=0

def sweep (d : ℕ) : Bool := !oddOK d || decide ((remaining d).Coprime (2^(64*d)+1))
def block (b : ℕ) : Bool := (List.range 64).all (fun j => sweep (64*b+j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem blocks (b : Fin 31) : block b=true := by
  fin_cases b <;> decide +kernel


theorem sweep_ok {d : ℕ} (hd : d<1954) : sweep d=true := by
  have hblocks : ∀ b : ℕ, b<31 → block b=true := fun b hb => by
    simpa using blocks ⟨b, hb⟩
  have h := (List.all_eq_true.mp (hblocks (d/64) (by omega))) (d%64)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [Nat.div_add_mod] using h

theorem cover_hit {k d : ℕ} (hk : k<1954) (hd : d≤k) (hp : (128*k+1).Prime)
    (h : admissible k d=true) : hits (128*k+1) d=true := by
  simp only [admissible,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hdv⟩,h2⟩,h3⟩,h13⟩,h713⟩,hv⟩ := h
  have ho : oddOK d=true := by simp [oddOK,h2,h3,h13,h713]
  have hs := sweep_ok (lt_of_le_of_lt hd hk)
  simp only [sweep,ho,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hs
  by_contra! nhit
  have nh : hits (128*k+1) d=false := by simpa using nhit
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hdv
  have hjle : j≤1953/d := by
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn)).mpr
    rw [mul_comm,←hj]
    omega
  have hm := Finset.dvd_prod_of_mem
    (fun j => if hits (128*(d*j)+1) d then 1 else 128*(d*j)+1)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjle))
  have h1 : 128*k+1 ∣ remaining d := by
    change (if hits (128*(d*j)+1) d then 1 else 128*(d*j)+1) ∣ remaining d at hm
    simpa only [←hj,nh,Bool.false_eq_true,if_false] using hm
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hs h1 (Nat.dvd_of_mod_eq_zero hv))

end SeedCover

namespace SeedCover
def parts (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ :=
  ![2^64+1,t.2.2,(2^(64*t.2.1)+1)/(2^64+1)/t.2.2]

def factorsOK (t : ℕ × ℕ × ℕ) : Prop :=
  (∀ i, parts t i % 3 = 2) ∧
  (∀ i j, i ≠ j → (parts t i).Coprime (parts t j)) ∧
  (∀ i, parts t i ∣ 2^(64*t.2.1)+1)

instance (t : ℕ × ℕ × ℕ) : Decidable (factorsOK t) := by unfold factorsOK; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_parts : certs.all (fun t => decide (factorsOK t)) = true := by decide +kernel

theorem cover {k d : ℕ} (hk : k < 1954) (hd : d ≤ k) (hp : (128*k+1).Prime)
    (h : admissible k d = true) :
    ∃ t ∈ certs, t.1=128*k+1 ∧ t.2.1 ∣ d ∧ factorsOK t := by
  obtain ⟨t,ht,hx⟩ := List.any_eq_true.mp (cover_hit hk hd hp h)
  simp only [Bool.and_eq_true,beq_iff_eq] at hx
  exact ⟨t,ht,hx.1,Nat.dvd_of_mod_eq_zero hx.2,of_decide_eq_true (List.all_eq_true.mp all_parts t ht)⟩
end SeedCover

namespace SeedCover

/-- Reduce the unknown odd exponent to a divisor of the small prime's predecessor. -/
theorem gcd_seed {r k u : ℕ} (hp : r.Prime) (hr : r = 128*k+1)
    (hk : 0 < k) (hd : r ∣ 2^(64*u)+1) :
    r ∣ 2^(64*Nat.gcd u k)+1 := by
  have : Fact r.Prime := ⟨hp⟩
  have : Fact (2 < r) := ⟨by omega⟩
  let x : ZMod r := 2^64
  have h2 : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le.mpr (show 2 < r by omega)) (Nat.le_of_dvd (by decide) h)
  have hneg : x^u = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    change (2 : ZMod r)^(64*u)+1 = 0 at h
    change (2^64 : ZMod r)^u = -1
    rw [← pow_mul]
    exact eq_neg_of_add_eq_zero_left h
  have h2u : orderOf x ∣ 2*u := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul,hneg]
    norm_num
  have h2k : orderOf x ∣ 2*k := by
    apply orderOf_dvd_of_pow_eq_one
    change ((2:ZMod r)^64)^(2*k)=1
    rw [← pow_mul,show 64*(2*k)=r-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2
  have h := Nat.dvd_gcd h2u h2k
  rw [Nat.gcd_mul_left] at h
  have hsq : (x^(Nat.gcd u k))^2=1 := by
    rw [← pow_mul,mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  have hno : x^(Nat.gcd u k) ≠ 1 := by
    intro he
    obtain ⟨j,hj⟩ := Nat.gcd_dvd_left u k
    have hh : x^u=1 := by conv_lhs => rw [hj,pow_mul,he,one_pow]
    exact ZMod.neg_one_ne_one (hneg.symm.trans hh)
  have hm := (sq_eq_one_iff.mp hsq).resolve_left hno
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow_mul]
  change x^(Nat.gcd u k)+1=0
  rw [hm,neg_add_cancel]

end SeedCover

namespace SeedCover

theorem three_factors {r a : ℕ}
    (hr : r.Prime) (hrb : r < 250100) (h128 : 128 ∣ r-1)
    (ha : a%128=64) (hc : a.Coprime 39) (hm : ¬713 ∣ a)
    (hseed : r ∣ 2^a+1) :
    ∃ t ∈ certs, t.1=r ∧ t.2.1 ∣ a/64 ∧
      (∀ i, parts t i % 3=2) ∧ (∀ i j, i≠j → (parts t i).Coprime (parts t j)) ∧
      (∀ i, parts t i ∣ 2^a+1) := by
  obtain ⟨k,hk⟩ := h128
  have hr2 := hr.two_le
  have heq : r=128*k+1 := by omega
  have hkpos : 0<k := by omega
  let u := a/64
  have hau : a=64*u := by dsimp [u]; omega
  have hu : Odd u := by exact ⟨a/128, by dsimp [u]; omega⟩
  let d := Nat.gcd u k
  have du : d ∣ u := Nat.gcd_dvd_left _ _
  have dk : d ∣ k := Nat.gcd_dvd_right _ _
  have da : d ∣ a := du.trans (hau ▸ dvd_mul_left _ _)
  have dodd : Odd d := by obtain ⟨w,hw⟩ := du; exact (Nat.odd_mul.mp (hw ▸ hu)).1
  have dpos := Nat.gcd_pos_of_pos_right u hkpos
  have hres := gcd_seed hr heq hkpos (hau ▸ hseed)
  have nodiv (p : ℕ) (hp : p ∣ 39) (h : 1 < p) : ¬ p ∣ d := by
    intro hpd
    exact (Nat.ne_of_gt h) (Nat.eq_one_of_dvd_coprimes hc (hpd.trans da) hp)
  have hgood : admissible k d=true := by
    simp only [admissible,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨(show d ≠ 0 from dpos.ne'),Nat.mod_eq_zero_of_dvd dk⟩,
      Nat.odd_iff.mp dodd⟩,fun z => nodiv 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero z)⟩,
      fun z => nodiv 13 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero z)⟩,
      fun z => hm ((Nat.dvd_of_mod_eq_zero z).trans da)⟩,
      Nat.mod_eq_zero_of_dvd (heq ▸ hres)⟩
  obtain ⟨t,ht,htr,hdt,hmods,hcops,hdiv⟩ :=
    cover (by omega : k < 1954) (Nat.le_of_dvd hkpos dk) (heq ▸ hr) hgood
  have htu := hdt.trans du
  refine ⟨t,ht,htr.trans heq.symm,htu,hmods,hcops,?_⟩
  obtain ⟨j,hj⟩ := htu
  have hoj := (Nat.odd_mul.mp (hj ▸ hu)).2
  have hdseed : 2^(64*t.2.1)+1 ∣ 2^a+1 := by
    calc
      _ ∣ (2^(64*t.2.1))^j+1 := by
        simpa using hoj.nat_add_dvd_pow_add_pow (x:=2^(64*t.2.1)) (y:=1)
      _ = 2^a+1 := by rw [← pow_mul,hau,hj,mul_assoc]
  exact fun i => (hdiv i).trans hdseed

end SeedCover

namespace SeedCover
open SeedCoverSource
  (exponent_sieve repeated_of_seed_mod_three cofactor_count)

/-- Three disjoint binary-seed factors charge three different repeated primes, and
the companion of the sixth Fermat number adds one further repeated prime. -/
theorem cardinality {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hupper : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (hb : 274177^2 ∣ n ∨ 137089^2 ∣ n) (hrb : r<250100) (hrS : r∈S)
    (h128 : 128 ∣ r-1) (hd : r ∣ 2^padicValNat 2 n+1) :
    4 ≤ S.card ∧ (r%3=1 → 5 ≤ S.card) := by
  have ⟨hc,hm⟩ := exponent_sieve h hS hz hupper ha h5 hsmall hb
  obtain ⟨t,ht,htr,_,hmods,hcops,hdiv⟩ :=
    three_factors ((hS _).mp hrS).1 hrb h128 ha hc hm hd
  have force := fun {p : ℕ} (hp : p.Prime) (hpd : p ∣ 2^padicValNat 2 n+1) (hp3 : p%3=2) =>
    repeated_of_seed_mod_three h hS (fun z hzS => (hz z hzS).1) ha h5 hp hpd hp3
  obtain ⟨b,hbS,hbval⟩ : ∃ b ∈ S, b=137089 ∨ b=274177 := by
    rcases hb with hb | hb
    · exact ⟨274177,(hS _).mpr ⟨by norm_num,by decide,hb⟩,Or.inr rfl⟩
    · exact ⟨137089,(hS _).mpr ⟨by norm_num,by decide,hb⟩,Or.inl rfl⟩
  have hbm : b%3=1 := hbval.elim (fun e => e ▸ (by decide)) (fun e => e ▸ (by decide))
  have hfour := cofactor_count (parts t) hmods hcops hdiv (fun _ => force) hbS hbm
  refine ⟨hfour,?_⟩
  intro hr3
  have r137 : r ≠ 137089 := by
    have checked : certs.all (fun t => t.1 != 137089) = true := by decide +kernel
    simpa [htr] using (List.all_eq_true.mp checked t ht)
  have hb_ne : b ≠ r := by rcases hbval with rfl|rfl <;> omega
  have hb' := Finset.mem_erase.mpr ⟨hb_ne,hbS⟩
  have hcard := cofactor_count (parts t) hmods hcops hdiv
    (fun p hp hpd hp3 => Finset.mem_erase.mpr ⟨fun he => by subst p; omega,force hp hpd hp3⟩) hb' hbm
  rw [Finset.card_erase_of_mem hrS] at hcard
  omega

end SeedCover

namespace SeedCover
open Finset

theorem four_weight {S : Finset ℕ} {b p q : ℕ}
    (hsize : S.card=4) (hb : b∈S) (hQ : 67280421310721∈S)
    (hp : p∈S) (hq : q∈S)
    (hbmin : 137089≤b) (hpmin : 40000≤p) (hqmin : 40000≤q)
    (hnQ : b≠67280421310721) (hbp : b≠p) (hbq : b≠q)
    (hpQ : p≠67280421310721) (hqQ : q≠67280421310721) (hpq : p≠q) :
    ∏ z∈S,(1+5/(z:ℚ)) < 2501/2500 := by
  let T : Finset ℕ := {b,67280421310721,p,q}
  have hT : T⊆S := by simpa [T,insert_subset_iff] using And.intro hb ⟨hQ,hp,hq⟩
  have hsizeT : T.card=4 := by
    simp [T,hnQ,hbp,hbq,Ne.symm hpQ,Ne.symm hqQ,hpq]
  have hEq := eq_of_subset_of_card_le hT (by omega)
  rw [←hEq]
  simp only [T,prod_insert,mem_insert,mem_singleton,hnQ,hbp,hbq,Ne.symm hpQ,Ne.symm hqQ,hpq,
    or_self,not_false_eq_true,prod_singleton]
  have hb' : (137089:ℚ)≤b := by exact_mod_cast hbmin
  have hp' : (40000:ℚ)≤p := by exact_mod_cast hpmin
  have hq' : (40000:ℚ)≤q := by exact_mod_cast hqmin
  calc
    _ ≤ (1+5/(137089:ℚ))*((1+5/(67280421310721:ℚ))*((1+5/(40000:ℚ))*(1+5/(40000:ℚ)))) := by
      gcongr <;> norm_num
    _ < 2501/2500 := by norm_num

end SeedCover

namespace SeedCover
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open SeedCoverSource
  (cofactor_count prime_67280421310721)

def smallProduct : ℕ := ∏ j∈Finset.range 313, (128*j+1)

private theorem large_part {q e : ℕ} (hp : q.Prime) (hq : 2<q)
    (hd : q ∣ 2^(64*e)+1) (hc : smallProduct.Coprime (2^(64*e)+1)) : 40000 ≤ q := by
  by_contra! h
  have h128 : 128 ∣ q-1 := direct_order_dvd (k:=6) hp hq (dvd_mul_right _ _) hd
  obtain ⟨j,hj⟩ := h128
  have hmem : j ∈ Finset.range 313 := Finset.mem_range.mpr (by omega)
  have hj' : q=128*j+1 := by omega
  have hqG : q ∣ smallProduct := hj' ▸ Finset.dvd_prod_of_mem (fun i => 128*i+1) hmem
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hqG hd)

private theorem different {a b x y : ℕ} (hc : a.Coprime b) (hx : x.Prime)
    (h1 : x∣a) (h2 : y∣b) : x≠y := by
  rintro rfl
  exact hx.ne_one (Nat.eq_one_of_dvd_coprimes hc h1 h2)

theorem four_case_arithmetic {a r b : ℕ} {S : Finset ℕ}
    (hsize : S.card=4) (hb : b∈S) (hval : b=137089 ∨ b=274177)
    (hQ : 67280421310721∈S) (hz : ∀ z∈S,128≤z)
    (hthick : 2501/2500 < ∏ z∈S,(1+5/(z:ℚ)))
    (force : ∀ p : ℕ,p.Prime → p∣2^a+1 → p%3=2 → p∈S)
    {t : ℕ × ℕ × ℕ} (htr : t.1=r)
    (hsplit : t.1=7937 ∨ t.1=11777 ∨ t.2.1=55 ∨ smallProduct.Coprime (2^(64*t.2.1)+1))
    (hf : factorsOK t) (hs : 2^(64*t.2.1)+1 ∣ 2^a+1) :
    r=7937 ∨ r=11777 := by
  rcases hsplit with h|h|h55|hc
  · exact Or.inl (htr ▸ h)
  · exact Or.inr (htr ▸ h)
  · exfalso
    let D : Fin 4 → ℕ := ![14081,286721,4829441,94758401]
    have hm : ∀ i,D i%3=2 := by decide +kernel
    have hp : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
    have hd : ∀ i,D i ∣ 2^(64*55)+1 := by decide +kernel
    rw [h55] at hs
    have hb3 : b%3=1 := hval.elim (fun e => e ▸ (by decide)) (fun e => e ▸ (by decide))
    have := cofactor_count D hm hp (fun i => (hd i).trans hs) force hb hb3
    omega
  · exfalso
    obtain ⟨hmods,hcop,hpart⟩ := hf
    obtain ⟨p,hp,hpd,hm⟩ := exists_prime_mod3 (parts t 1) (hmods 1)
    obtain ⟨q,hq,hqd,hn⟩ := exists_prime_mod3 (parts t 2) (hmods 2)
    have pdiv := hpd.trans (hpart 1)
    have qdiv := hqd.trans (hpart 2)
    have pS := force p hp (pdiv.trans hs) hm
    have qS := force q hq (qdiv.trans hs) hn
    have hbase : 67280421310721 ∣ parts t 0 := by change 67280421310721 ∣ 2^64+1; decide
    have hpQ := different (hcop 1 0 (by decide)) hp hpd hbase
    have hqQ := different (hcop 2 0 (by decide)) hq hqd hbase
    have hpq := different (hcop 1 2 (by decide)) hp hpd hqd
    have bp := hz p pS
    have bq := hz q qS
    have hbm : b%3=1 := hval.elim (fun e => e ▸ (by decide)) (fun e => e ▸ (by decide))
    have hbmin : 137089≤b := by rcases hval with rfl|rfl <;> decide
    have hbQ : b≠67280421310721 := by rcases hval with rfl|rfl <;> decide
    have hh := four_weight hsize hb hQ pS qS hbmin (large_part hp (by omega) pdiv hc)
      (large_part hq (by omega) qdiv hc) hbQ (by omega) (by omega) hpQ hqQ hpq
    exact (lt_asymm hthick hh)

end SeedCover

namespace SeedCover
def splitOK (t : ℕ × ℕ × ℕ) : Prop :=
  t.1=7937 ∨ t.1=11777 ∨ t.2.1=55 ∨ smallProduct.Coprime (2^(64*t.2.1)+1)
instance (t : ℕ × ℕ × ℕ) : Decidable (splitOK t) := by unfold splitOK; infer_instance
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem small_census : certs.all (fun t => decide (splitOK t)) = true := by decide +kernel
end SeedCover

namespace SeedCover
open SeedCoverSource
  (exponent_sieve repeated_of_seed_mod_three prime_67280421310721)

def rowInfo (t : ℕ × ℕ × ℕ) : Prop :=
  t.2.1 ∈ ([23,31,43,55,59,73,77,103,119,131,157,167,175,181,191,223,227,233,235,281,331,421,433,445,505,511,541,661,757,877,937] : List ℕ) ∧ t.1 ∣ 2^(64*t.2.1)+1 ∧
  (t.1=7937 → t.2.1=31) ∧ (t.1=11777 → t.2.1=23)
instance (t : ℕ × ℕ × ℕ) : Decidable (rowInfo t) := by unfold rowInfo; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem allInfo : certs.all (fun t => decide (rowInfo t))=true := by decide +kernel

private theorem short_seed_divides {a d : ℕ} (ha : a%128=64) (hd : d∣a/64) :
    2^(64*d)+1 ∣ 2^a+1 := by
  have hap : a=64*(a/64) := by omega
  have odd : Odd (a/64) := ⟨a/128,by omega⟩
  obtain ⟨j,hj⟩ := hd
  have hoj := (Nat.odd_mul.mp (hj ▸ odd)).2
  calc
    _ ∣ (2^(64*d))^j+1 := by simpa using hoj.nat_add_dvd_pow_add_pow (x:=2^(64*d)) (y:=1)
    _ = 2^a+1 := by rw [← pow_mul,hap,hj,mul_assoc]

theorem two_case_result : ∀ n r : ℕ, ∀ S : Finset ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀ z∈S,128≤z ∧ S.card+3≤z) →
    (∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S,(1+5/(z:ℚ)) →
    (∀ q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    5∣n → (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    padicValNat 2 n%128=64 → r<250100 → r∈S → 128∣r-1 → r∣2^padicValNat 2 n+1 →
    ∃ d∈([23,31,43,55,59,73,77,103,119,131,157,167,175,181,191,223,227,233,235,281,331,421,433,445,505,511,541,661,757,877,937] : List ℕ),
      d∣padicValNat 2 n/64 ∧ r∣2^(64*d)+1 ∧ 4≤S.card ∧
      (S.card=4 → (r=7937 ∧ d=31) ∨ (r=11777 ∧ d=23)) := by
  intro n r S hn hS hz upper thick small h5 companion hQ ha rb rS h128 seed
  obtain ⟨hc,hm⟩ := exponent_sieve hn hS hz upper ha h5 small companion
  obtain ⟨t,ht,htr,hdu,_,_,_⟩ := three_factors ((hS _).mp rS).1 rb h128 ha hc hm seed
  obtain ⟨horders,hshort,h31,h23⟩ := of_decide_eq_true (List.all_eq_true.mp allInfo t ht)
  have four := (cardinality hn hS hz upper ha h5 small companion rb rS h128 seed).1
  refine ⟨t.2.1,horders,hdu,htr ▸ hshort,four,?_⟩
  intro h4
  have hs := short_seed_divides ha hdu
  have hsplit := of_decide_eq_true (List.all_eq_true.mp small_census t ht)
  have hf := of_decide_eq_true (List.all_eq_true.mp all_parts t ht)
  obtain ⟨b,bS,bval⟩ : ∃ b ∈ S, b=137089 ∨ b=274177 := by
    rcases companion with hab | hab
    · exact ⟨274177,(hS _).mpr ⟨by norm_num,by decide,hab⟩,Or.inr rfl⟩
    · exact ⟨137089,(hS _).mpr ⟨by norm_num,by decide,hab⟩,Or.inl rfl⟩
  have QS := (hS _).mpr ⟨prime_67280421310721,by decide,hQ⟩
  have hcases := four_case_arithmetic h4 bS bval QS (fun z zS => (hz z zS).1) thick
    (fun _ hp hd h3 => repeated_of_seed_mod_three hn hS (fun z zS => (hz z zS).1) ha h5 hp hd h3)
    htr hsplit hf hs
  rcases hcases with hr | hr
  · exact Or.inl ⟨hr,h31 (htr.trans hr)⟩
  · exact Or.inr ⟨hr,h23 (htr.trans hr)⟩

end SeedCover

namespace SeedCover
open SeedCoverSource (cofactor_count)
/-! For each odd multiplier below, the listed divisors and the remaining quotient
give pairwise coprime factors that are all 2 modulo 3. FactorDB supplied hints.
The checks do not assume that any of the listed numbers is prime. -/

theorem count_23 {a b : ℕ} {S : Finset ℕ} (hs : 2^1472+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 8 ≤ S.card := by
  let D : Fin 7 → ℕ := ![11777,
    67280421310721,
    33523098516168294853846224641,
    311940413960313330194586438395946497,
    221201329058694006864983554072724303142401,
    134933628653476835877432928792686879910590214913,
    (2^1472+1)/247313091642521391734215829399526033132774351867884912569196306282372821334891753648301185531178346008211821833960466110391323347734211122986820857159455958192635424015617]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^1472+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_43 {a b : ℕ} {S : Finset ℕ} (hs : 2^2752+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 8 ≤ S.card := by
  let D : Fin 7 → ℕ := ![176129,
    1166849,
    9852780322817,
    67280421310721,
    106759993034138773471010286013697,
    2766281180024143201441056360608513,
    (2^2752+1)/40234433309728374765222146124526234564584169092119094542119539674609397306555406550094545125579022774017]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^2752+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_55 {a b : ℕ} {S : Finset ℕ} (hs : 2^3520+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 10 ≤ S.card := by
  let D : Fin 9 → ℕ := ![14081,
    286721,
    4829441,
    94758401,
    96645260801,
    67280421310721,
    60299259845689822028046342401,
    23564925493739232585714389517039188697110867273666311616122161283288278853470338163883506211868864744899427472824924193932033,
    (2^3520+1)/17070840579571277030087528302878335512975075276491930298365638008969078915955685362736183628106266848896347412256595339707348004738293896464983086278586139978875815217898725707506367134468876178294931713]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^3520+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_59 {a b : ℕ} {S : Finset ℕ} (hs : 2^3776+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![75521,
    438017,
    67280421310721,
    9495725502671944010560483193957633,
    (2^3776+1)/21133700695190640568331842825039073634040527011062458700801]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^3776+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_77 {a b : ℕ} {S : Finset ℕ} (hs : 2^4928+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![98561,
    67280421310721,
    60299259845689822028046342401,
    23564925493739232585714389517039188697110867273666311616122161283288278853470338163883506211868864744899427472824924193932033,
    (2^4928+1)/9422623880035759245806292820604463551202598238703388883003144444204479327347088680432507526918045847530676678042835268312762146061411255648078511928207017233402048178499073]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^4928+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_119 {a b : ℕ} {S : Finset ℕ} (hs : 2^7616+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 8 ≤ S.card := by
  let D : Fin 7 → ℕ := ![544001,
    76138241,
    131848193,
    67280421310721,
    19632633765734319603254407700647195022608373249,
    221072365107553611656957468487531913626104573424311393810678925025269352010018691424110891901836248567124972080500724159164397090880114484969423636866833762998216779563135825844302275061146435173517319041223069357350978551854359802610894510730106369,
    (2^7616+1)/1594697980955771549546862826272772480336836461694562496405621938552490710065196436520691859420333209022423225596960919695439097415481922742007359655878240636057005258348743625220889315894530930127160051038676528609096242396725136845557414202841983225700228279510509674878628947703175242635063231138009436516901986782700872529914113]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^7616+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_157 {a b : ℕ} {S : Finset ℕ} (hs : 2^10048+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![40193,
    67280421310721,
    320045417639432209714433,
    87529799048005908903783316481,
    (2^10048+1)/75754191987004858086236066585297064543501347529416751628181218631808769]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^10048+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_175 {a b : ℕ} {S : Finset ℕ} (hs : 2^11200+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![286721,
    96645260801,
    34046732396801,
    67280421310721,
    (2^11200+1)/63475218518393273505431415038174889632317441]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^11200+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_223 {a b : ℕ} {S : Finset ℕ} (hs : 2^14272+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![57089,
    24331019777,
    67280421310721,
    1443445986271836068609,
    (2^14272+1)/134896905464204932415323642325138441439462807695617]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^14272+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_235 {a b : ℕ} {S : Finset ℕ} (hs : 2^15040+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![60161,
    240641,
    286721,
    96645260801,
    (2^15040+1)/401166569972479494838590721]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^15040+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_445 {a b : ℕ} {S : Finset ℕ} (hs : 2^28480+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 8 ≤ S.card := by
  let D : Fin 7 → ℕ := ![113921,
    286721,
    6607361,
    5408670977,
    96645260801,
    1924697834753,
    (2^28480+1)/217132588599996720021832146848605299838305887297281]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^28480+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_505 {a b : ℕ} {S : Finset ℕ} (hs : 2^32320+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) : 6 ≤ S.card := by
  let D : Fin 5 → ℕ := ![129281,
    286721,
    96645260801,
    16720972499969,
    (2^32320+1)/59901307268842960706093056494029569]
  have hm : ∀ i,D i%3=2 := by decide +kernel
  have hc : ∀ i j,i≠j → (D i).Coprime (D j) := by decide +kernel
  have hd : ∀ i,D i ∣ 2^32320+1 := by decide +kernel
  exact cofactor_count D hm hc (fun i => (hd i).trans hs) force hb hbm

theorem count_by_index {a b d : ℕ} {S : Finset ℕ} (hs : 2^(64*d)+1 ∣ 2^a+1)
    (force : ∀ p : ℕ, p.Prime → p ∣ 2^a+1 → p%3=2 → p∈S)
    (hb : b∈S) (hbm : b%3=1) (base : 4≤S.card) :
    (if d=55 then 10 else if d∈([23,43,119,445] : List ℕ) then 8 else if d∈([59,77,157,175,223,235,505] : List ℕ) then 6 else 4) ≤ S.card := by
  split
  · rename_i h; subst d; exact count_55 hs force hb hbm
  · split
    · rename_i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact count_23 hs force hb hbm
      · exact count_43 hs force hb hbm
      · exact count_119 hs force hb hbm
      · exact count_445 hs force hb hbm
    · split
      · rename_i h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact count_59 hs force hb hbm
        · exact count_77 hs force hb hbm
        · exact count_157 hs force hb hbm
        · exact count_175 hs force hb hbm
        · exact count_223 hs force hb hbm
        · exact count_235 hs force hb hbm
        · exact count_505 hs force hb hbm
      · exact base
end SeedCover

namespace SeedCover
open SeedCoverSource (repeated_of_seed_mod_three)

theorem witness_result : ∀ n r : ℕ, ∀ S : Finset ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀ z∈S,128≤z ∧ S.card+3≤z) →
    (∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    2501/2500 < ∏ z∈S,(1+5/(z:ℚ)) →
    (∀ q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    5∣n → (274177^2∣n ∨ 137089^2∣n) → 67280421310721^2∣n →
    padicValNat 2 n%128=64 → r<250100 → r∈S → 128∣r-1 → r∣2^padicValNat 2 n+1 →
    ∃ d∈([23,31,43,55,59,73,77,103,119,131,157,167,175,181,191,223,227,233,235,281,331,421,433,445,505,511,541,661,757,877,937] : List ℕ),
      d∣padicValNat 2 n/64 ∧ r∣2^(64*d)+1 ∧ 4≤S.card ∧
      (S.card=4 → r=7937 ∧ d=31) ∧
      (if d=55 then 10 else if d∈([23,43,119,445] : List ℕ) then 8 else if d∈([59,77,157,175,223,235,505] : List ℕ) then 6 else 4) ≤ S.card := by
  intro n r S hn hS hz upper thick small h5 companion hQ ha rb rS h128 seed
  obtain ⟨d,hl,hdu,hshort,base,cases⟩ :=
    two_case_result n r S hn hS hz upper thick small h5 companion hQ ha rb rS h128 seed
  have hs := short_seed_divides ha hdu
  obtain ⟨b,bS,bval⟩ : ∃ b ∈ S, b=137089 ∨ b=274177 := by
    rcases companion with hab|hab
    · exact ⟨274177,(hS _).mpr ⟨by norm_num,by decide,hab⟩,Or.inr rfl⟩
    · exact ⟨137089,(hS _).mpr ⟨by norm_num,by decide,hab⟩,Or.inl rfl⟩
  have hbm : b%3=1 := bval.elim (fun e => e ▸ (by decide)) (fun e => e ▸ (by decide))
  have force := fun {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^padicValNat 2 n+1) (h3 : p%3=2) =>
    repeated_of_seed_mod_three hn hS (fun z zS => (hz z zS).1) ha h5 hp hd h3
  have hc := count_by_index hs (fun _ => force) bS hbm base
  refine ⟨d,hl,hdu,hshort,base,?_,hc⟩
  intro h4
  rcases cases h4 with good|⟨_,rfl⟩
  · exact good
  · have bad := count_23 hs (fun _ => force) bS hbm
    exact False.elim ((by decide : ¬ 8 ≤ 4) (h4 ▸ bad))

end SeedCover


-- Credit: @billylubanski
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R2.H1 := SeedCover.witness_result
