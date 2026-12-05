import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Fixed-prime bounds for the thick kernel when the two-adic valuation is 64 modulo 128

Write Q = 67280421310721 and a = v₂(n). The unitary divisor product forces
Q to have positive multiplicity divisible by eight. If the multiplicity of
274177 is even, it too is positive and divisible by eight. If it is odd,
137089 occurs with positive multiplicity divisible by eight.

In either case the least repeated odd prime p other than 137089 is between
3151 and 201259. There are at most 18 repeated odd primes. If 7927 does not
occur exactly once, the upper endpoints improve to 36655 for p and eight for
the number of repeated odd primes. Both hypotheses ask for a bound depending on this fixed p.
Taking a maximum over the finite interval recovers a uniform bound.
When exactly three odd primes repeat, the multiplicity of Q is divisible by 256.
The even case forces 2048 to divide the multiplicity of 274177. In the odd
case 274177 occurs once and 8192 divides the multiplicity of 137089.
Every prime dividing a/64 is at least 41 in both cases. The third prime p
also forces a prime of multiplicity one: 2p-1 if p is 1 modulo 3, and 4p-1
if p is 2 modulo 3. The small upper bounds on this companion in H1 and H2
come from bounding the contribution of all other odd parts. When exactly
three odd primes repeat, 7927 also occurs exactly once in both branches.
The finite exclusions bound the product of all high primes and exhaust the
possible low factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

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
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17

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

lemma component_factor {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun t ↦ 1 + t ^ n.factorization t) hmem
  rw [prod_eq_two_mul h, add_comm] at hprod
  exact (hq.dvd_mul.mp (hd.trans hprod)).resolve_left hq2

lemma component_odd_multiple {p q e d : ℕ}
    (hd : q ∣ p ^ d + 1) (he : e = d * (2 * (e / (2*d)) + 1)) : q ∣ p ^ e + 1 := by
  have ho : Odd (2 * (e / (2*d)) + 1) := ⟨e / (2*d), rfl⟩
  have ht := ho.nat_add_dvd_pow_add_pow (p ^ d) 1
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hd.trans ht

lemma no_second_five {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h25 : ¬ 5 ^ 2 ∣ n) (h19 : 19 ∣ n) (he19 : n.factorization 19 = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hne : p ≠ 19) : ¬ 5 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hsub : ({19, p} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨by decide, h19, h.2.ne'⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩))
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun t ↦ 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair (Ne.symm hne), prod_eq_two_mul h, he19, pow_one] at hh
  have h25d : 25 ∣ 2*n := (mul_dvd_mul (by decide : 5 ∣ 1 + 19) (by simpa [add_comm] using hd)).trans hh
  exact h25 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25d)

lemma eight_dvd_of_components {p e u v w : ℕ}
    (hu : u ∣ p + 1) (hv : v ∣ p ^ 2 + 1) (hw : w ∣ p ^ 4 + 1)
    (nu : ¬ u ∣ p ^ e + 1) (nv : ¬ v ∣ p ^ e + 1) (nw : ¬ w ∣ p ^ e + 1) : 8 ∣ e := by
  have h1 : 2 ∣ e := by
    by_contra hh
    apply nu
    exact component_odd_multiple (d := 1) (by simpa using hu) (by omega)
  have h2 : 4 ∣ e := by
    by_contra hh
    exact nv (component_odd_multiple hv (by omega))
  by_contra hh
  exact nw (component_odd_multiple hw (by omega))

lemma exponent_double_class {e : ℕ} (he : 2 ∣ e) (h : ¬ 4 ∣ e) : e = 2 * (2 * (e / 4) + 1) := by omega

lemma exponent_four_class {e : ℕ} (he : 4 ∣ e) (h : ¬ 8 ∣ e) : e = 4 * (2 * (e / 8) + 1) := by omega

lemma exponent_odd_class {e : ℕ} (he : Odd e) : e = 1 * (2 * (e / 2) + 1) := by
  obtain ⟨t, ht⟩ := he
  omega

set_option maxHeartbeats 600000 in
theorem forced_eighth_powers {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hsz : 2 ≤ S.card) (ha : padicValNat 2 n % 128 = 64) (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) ∧
    ((274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) ∨
     (137089 ^ 8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177))) := by
  have primeA : Nat.Prime 274177 := by norm_num
  have primeB : Nat.Prime 137089 := by norm_num
  have primeQ := prime_67280421310721
  have absent (q : ℕ) (hq : q.Prime) (hs : q < 1899)
      (hbad : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783) : ¬ q ∣ n := by
    intro hqN
    have hx := hsmall q hq hqN hs
    rcases hbad with ⟨q2, q3, q5, q7, q19, q31, q223, q991, q1783⟩
    simp [q2, q3, q5, q7, q19, q31, q223, q991, q1783] at hx
  have noSq (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hlt : p < 2626) : ¬ p ^ 2 ∣ n := by
    intro hd
    have hbound := kernel_pointwise_budget ((hS p).mpr ⟨hp, hodd, hd⟩) hz hupper
    omega
  have single (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hpn : p ∣ n) (hlt : p < 2626) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
    have hlt2 : ¬ 2 ≤ n.factorization p := fun hh ↦ noSq p hp hodd hlt ((hp.pow_dvd_iff_le_factorization h.2.ne').mpr hh)
    omega
  have no2617 : ¬ 2617 ∣ n := by
    intro hd
    have hp : Nat.Prime 2617 := by norm_num
    have he := single 2617 hp (by decide) hd (by decide)
    apply absent 11 (by decide) (by decide) (by decide)
    apply component_factor h hp hd (by decide) (by decide)
    rw [he]
    decide
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have seedbase : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have he : padicValNat 2 n = 64 * (2 * (padicValNat 2 n / 128) + 1) := by omega
    rw [he]
    exact odd_mult ⟨padicValNat 2 n / 128, rfl⟩
  have seedFactor (q : ℕ) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hd : q ∣ 2 ^ 64 + 1) : q ∣ n := by
    apply component_factor h Nat.prime_two h2 hq hq2
    rw [Nat.factorization_def n Nat.prime_two]
    exact hd.trans seedbase
  have hQN := seedFactor _ primeQ (by decide) (by decide)
  have hAN := seedFactor _ primeA (by decide) (by decide)
  have banned {p q : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hnq : ¬ q ∣ n) :
      ¬ q ∣ p ^ n.factorization p + 1 := fun hd ↦ hnq (component_factor h hp hpn hq hq2 hd)
  have notFive {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hne : p ≠ 19) : ¬ 5 ∣ p ^ n.factorization p + 1 :=
    no_second_five h (noSq 5 (by decide) (by decide) (by decide)) h19 (single 19 (by decide) (by decide) h19 (by decide)) hp hpn hne
  have lift8 {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (he : 8 ∣ n.factorization p) : p ^ 8 ∣ n := by
    exact (hp.pow_dvd_iff_le_factorization h.2.ne').mpr
      (Nat.le_of_dvd (hp.factorization_pos_of_dvd h.2.ne' hpn) he)
  have hQ8 : 8 ∣ n.factorization 67280421310721 := by
    apply eight_dvd_of_components (p := 67280421310721) (u := 109) (v := 13) (w := 17) (by decide) (by decide) (by decide)
    all_goals exact banned primeQ hQN (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
  refine ⟨⟨lift8 primeQ hQN hQ8, hQ8⟩, ?_⟩
  by_cases he : Odd (n.factorization 274177)
  · have hd : 137089 ∣ 274177 ^ n.factorization 274177 + 1 := by
      apply component_odd_multiple (d := 1) (by decide)
      exact exponent_odd_class he
    have hBN := component_factor h primeA hAN primeB (by decide) hd
    have hB8 : 8 ∣ n.factorization 137089 := by
      apply eight_dvd_of_components (p := 137089) (u := 5) (v := 109) (w := 313) (by decide) (by decide) (by decide)
      · exact notFive primeB hBN (by decide)
      all_goals exact banned primeB hBN (by norm_num) (by decide) (absent _ (by norm_num) (by decide) (by decide))
    exact Or.inr ⟨lift8 primeB hBN hB8, hB8, he⟩
  · have hev : 2 ∣ n.factorization 274177 := by
      exact (Nat.not_odd_iff_even.mp he).two_dvd
    have h4 : 4 ∣ n.factorization 274177 := by
      by_contra hh
      exact notFive primeA hAN (by decide) (component_odd_multiple (d := 2) (by decide) (exponent_double_class hev hh))
    have h8 : 8 ∣ n.factorization 274177 := by
      by_contra hh
      exact banned primeA hAN (show Nat.Prime 2617 by norm_num) (by decide) no2617
        (component_odd_multiple (d := 4) (by decide) (exponent_four_class h4 hh))
    exact Or.inl ⟨lift8 primeA hAN h8, h8⟩

-- The chain weights and parent tables below are from @adammcarter's merged
-- Erdos1052C16.node_pair_in and node_pair_out. The two chains share one
-- certificate, with a different terminal weight at 991 and a different
-- allowance for odd parts supported on S.
namespace PrimeKernelBudget

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

-- The chain argument of Erdos1052C11.masterU by @adammcarter, with the
-- estimate for the non-Mersenne leaves supplied by the caller.
private theorem masterLeaves {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ N) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-(D))))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine hD _ (fun q hq ↦ hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem chain_certificate {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (tail δ : ℚ)
    (hD : (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ N) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-((4 / 3 * (7866 / 7862) * δ)))))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P)
    (gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q)
    (mode : (7927 ∉ P ∧ tail = 126848 / 126846 ∧ δ = 1 / 5848) ∨
      (7927 ∈ P ∧ 7927 ∉ N ∧
        tail = 7928 / 7927 * (1014656 / 1014654) ∧ δ = 1 / 11521)) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have tails : tail = 126848 / 126846 ∨ tail = 7928 / 7927 * (1014656 / 1014654) :=
    mode.elim (fun h ↦ Or.inl h.2.1) (fun h ↦ Or.inr h.2.2.1)
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * tail) else
      if p = 991 then 992 / 991 * tail else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * tail) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * tail := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; rcases tails with rfl | rfl <;> norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; rcases tails with rfl | rfl <;> norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterLeaves hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * δ) (by
    rcases mode with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; rcases tails with rfl | rfl <;> norm_num
    by_cases e991 : c = 991
    · subst e991
      rcases mode with ⟨none, rfl, _⟩ | ⟨m7927, _, rfl, _⟩
      · have hge : 126847 ≤ p := T991c (hP p hp).1 hd
          (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
          (fun r hr hr2 hrd ↦ if hrN : r ∈ N then (by have := hNb r hrN; omega)
            else hmin r hr hr2 hrN hrd)
          (fun eq ↦ none (eq ▸ hp))
        rw [b991]
        exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
      · obtain rfl : p = 7927 := S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
          p hp 7927 m7927 hd (by norm_num)
        rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      rcases mode with ⟨none, _, _⟩ | ⟨_, outsideN, _, _⟩
      · exact False.elim (none hc)
      · have hge : 1014655 ≤ p := by
          by_contra! low
          apply (not_le.mpr low) (T7927w (hP p hp).1 hd
            (S4b 7927 (by norm_num) (by norm_num) outsideN p hp) ?_)
          intro r hr hr2 hrd
          by_cases rn : r ∈ N
          · have ne : r ≠ 7927 := fun eq ↦ outsideN (eq ▸ rn)
            have cop := (Nat.coprime_primes (show Nat.Prime 7927 by norm_num) hr).mpr ne.symm
            have bound := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd hd hrd)
            have large := hNb r rn
            omega
          · exact hmin r hr hr2 rn hrd
        rw [b7927]
        exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases tails with rfl | rfl <;> norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]
    rcases mode with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> norm_num

/-- The full Euler product for the repeated primes inherits a factor of 1/(k+3)
from the admissibility product whenever there are at least k repeated primes. -/
theorem reciprocal_budget {S : Finset ℕ} (k : ℕ) (hk : k ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097) :
    ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + (1 / ((k : ℚ) + 3)) * (4 / 2097) := by
  let c : ℚ := (k : ℚ) + 3
  have hc : 1 ≤ c := by
    dsimp [c]
    have hk0 : (0 : ℚ) ≤ k := by positivity
    linarith only [hk0]
  have cpos : 0 < c := by linarith
  have hkm : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have hden (z : ℕ) (h : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz z h
    linarith
  have dm (z : ℕ) : (z : ℚ) - 2 - S.card ≤ z - 1 := by
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hlarge : ∏ z ∈ S, (1 + c / ((z : ℚ) - 1)) ≤ 2101 / 2097 := by
    apply le_trans _ upper
    refine Finset.prod_le_prod (fun z h ↦ ?_) (fun z h ↦ ?_)
    · have hp : 0 < (z : ℚ) - 1 := (hden z h).trans_le (dm z)
      positivity
    · have first := div_le_div_of_nonneg_left cpos.le (hden z h) (dm z)
      have cm : c ≤ (S.card : ℚ) + 3 := by dsimp [c]; linarith
      have second := div_le_div_of_nonneg_right cm (hden z h).le
      have eq : ((z : ℚ) + 1) / (z - 2 - S.card) = 1 + ((S.card : ℚ) + 3) / (z - 2 - S.card) := by
        field_simp [(hden z h).ne']
        ring
      linarith only [first, second, eq]
  have hs := prod_one_add_mul_le S (fun z ↦ c / ((z : ℚ) - 1)) (1 / c) (by positivity)
    ((div_le_one cpos).mpr hc) (fun z h ↦ div_nonneg cpos.le ((hden z h).trans_le (dm z)).le)
  have heq (z : ℕ) (h : z ∈ S) :
      1 + (1 / c) * (c / ((z : ℚ) - 1)) = (z : ℚ) / (z - 1) := by
    have hp : 0 < (z : ℚ) - 1 := (hden z h).trans_le (dm z)
    field_simp [hp.ne', cpos.ne']
    ring
  rw [Finset.prod_congr rfl heq] at hs
  change _ ≤ 1 + (1 / c) * (4 / 2097)
  exact hs.trans (by
    have hgap : (∏ z ∈ S, (1 + c / ((z : ℚ) - 1))) - 1 ≤ 4 / 2097 := by linarith only [hlarge]
    linarith only [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 1 / c)])

theorem leaf_sum {S : Finset ℕ} (hN : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z) (d : ℚ)
    (hE : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + d) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (7866 / 7862) * d := by
  have huLarge (u : ℕ) (hu : u ∈ U) : 2622 ≤ u := by
    obtain ⟨u0, u1, smooth⟩ := hU u hu
    exact ((hN _ (smooth _ (Nat.minFac_prime u1) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero u0))
  have h1 : 1 ∉ U := fun h ↦ (hU 1 h).2.1 rfl
  have hs := smooth_recip S (fun z h ↦ (hN z h).1) (insert 1 U) (fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero, fun r hr hd ↦ False.elim ((not_lt_of_ge (Nat.le_of_dvd one_pos hd)) hr.one_lt)⟩
    · exact ⟨(hU u hu).1, (hU u hu).2.2⟩)
  rw [Finset.sum_insert h1] at hs
  simp only [Nat.cast_one, div_one] at hs
  have hsum : ∑ u ∈ U, 1 / (u : ℚ) ≤ d := by linarith only [hs, hE]
  calc
    _ ≤ ∑ u ∈ U, (4 / 3 * (7866 / 7862) * (1 / (u : ℚ))) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hx := xw_le (c := 2622) (by norm_num) (huLarge u hu)
      norm_num at hx ⊢
      exact hx
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

-- The balance equation requires enough weight from non-Mersenne leaves.
theorem required_leaf {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (known : 5 ∣ n ∧ 19 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n)
    (ha : 20 ≤ padicValNat 2 n) :
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → ¬ (∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-((4 / 3 * (7866 / 7862) * (1 / 5848)))))) ∧
    ((7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → ¬ (∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-((4 / 3 * (7866 / 7862) * (1 / 11521)))))) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 20) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z h ↦ ⟨((hS z).mp h).1, hz z h⟩
  have hNb := adm_ge_2100 hNS upper
  have hY := adm_hY hNS upper
  obtain ⟨K, K', P, hP, hK, _, hKr0, eq, hm⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, uniqueParent, _⟩ := facts hP hK eq
  have mem (q : ℕ) (hp : q.Prime) (hd : q ∣ n) (hl : q < 2100) (hq : q ≠ 2) : q ∈ P :=
    (hm q).mpr ⟨hp, hq, hd, big_notMem hNb hl⟩
  obtain ⟨d5,d19,d223,d991,d1783⟩ := known
  have m5 := mem 5 (by norm_num) d5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) d19 (by decide) (by decide)
  have m223 := mem 223 (by norm_num) d223 (by decide) (by decide)
  have m991 := mem 991 (by norm_num) d991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) d1783 (by decide) (by decide)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd ↦
    uniqueParent 3 (by decide) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd ↦
    uniqueParent 5 (by decide) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q qp lt
    obtain ⟨prime, neq, dvd, _⟩ := (hm q).mp qp
    have poss := small q prime dvd (lt.trans (by decide))
    rcases poss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact False.elim (neq rfl) | decide | norm_num at lt
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q qp ne3 ne5 ne7 ne19 ne31 ne223
    by_contra! low
    obtain ⟨prime, ne2, hd, _⟩ := (hm q).mp qp
    have poss := small q prime hd (low.trans (by decide))
    rcases poss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  have n607 : 607 ∉ P := by
    intro hp
    have hh := small 607 (by norm_num) ((hm _).mp hp).2.2.1 (by decide)
    norm_num at hh
  have iff7927 : 7927 ∈ P ↔ 7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n := by
    rw [hm 7927, hS 7927]
    norm_num
  have transfer {D : ℚ} (good : (∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-(D)))) :
      (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-(D))) :=
    fun L ok ↦ good L (fun q hq ↦ (hm q).mp (ok q hq))
  constructor
  · intro out good
    exact chain_certificate hP hNS hK hKr hNb (126848 / 126846) (1 / 5848)
      (transfer good) eq ha T3 T5 hs m223 m991 m1783 n607 gap
      (Or.inl ⟨fun hs ↦ out (iff7927.mp hs), rfl, rfl⟩)
  · intro inside good
    have m7927 := iff7927.mpr inside
    exact chain_certificate hP hNS hK hKr hNb (7928 / 7927 * (1014656 / 1014654)) (1 / 11521)
      (transfer good) eq ha T3 T5 hs m223 m991 m1783 n607 gap
      (Or.inr ⟨m7927, ((hm _).mp m7927).2.2.2, rfl, rfl⟩)

theorem required_product {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (known : 5 ∣ n ∧ 19 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n)
    (ha : 20 ≤ padicValNat 2 n) (hc : 2 ≤ S.card) :
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) →
       1 + 1 / 5848 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1))) ∧
    ((7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → (∀ z ∈ S, 7927 ≤ z) →
       1 + 1 / 11521 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1))) := by
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z h ↦ ⟨((hS z).mp h).1, hz z h⟩
  have hge := ge_2622 (fun z zs ↦ (hNS z zs).1.ne_zero) (adm_hY5 hNS hc upper)
  have hN : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z := fun z zs ↦ ⟨(hNS z zs).1, hge z zs⟩
  obtain ⟨out, inside⟩ := required_leaf h hS hz upper small known ha
  constructor
  · intro h7927
    by_contra! bound
    exact out h7927 (fun L _ ↦ nleaf3 (fun z zs ↦ ⟨(hN z zs).1, (adm_ge_2100 hNS upper) z zs⟩)
      _ (by norm_num) (leaf_sum hN _ bound) L)
  · intro h7927 _
    by_contra! bound
    exact inside h7927 (fun L _ ↦ nleaf3 (fun z zs ↦ ⟨(hN z zs).1, (adm_ge_2100 hNS upper) z zs⟩)
      _ (by norm_num) (leaf_sum hN _ bound) L)

theorem euler_factor_antitone {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) :
    (y : ℚ) / (y - 1) ≤ (x : ℚ) / (x - 1) := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hxy']

/-- Keep the Euler factors of Q and b separate from the other k primes.
The estimates become sharpest when b is 137089 or 274177. -/
theorem reciprocal_fixed {S : Finset ℕ} {t b k : ℕ} (ht : 1 < t)
    (hQ : 67280421310721 ∈ S) (hb : b ∈ S) (hbQ : b ≠ 67280421310721) (hb1 : 1 < b)
    (hc : S.card ≤ k + 2) (hrest : ∀ z ∈ S, z ≠ b → t ≤ z) :
    ∏ z ∈ S, ((z : ℚ) / (z - 1)) ≤
      ((t : ℚ) / (t - 1)) ^ k * ((b : ℚ) / (b - 1)) * (67280421310721 / 67280421310720) := by
  let f (z : ℕ) : ℚ := (z : ℚ) / (z - 1)
  let T := S.erase 67280421310721
  have bT : b ∈ T := Finset.mem_erase.mpr ⟨hbQ, hb⟩
  have hcard : (T.erase b).card ≤ k := by
    rw [Finset.card_erase_of_mem bT]
    dsimp [T]
    rw [Finset.card_erase_of_mem hQ]
    omega
  have tpos : (1 : ℚ) < t := by exact_mod_cast ht
  have tOne : 1 ≤ f t := (le_div_iff₀ (by linarith : (0 : ℚ) < t - 1)).mpr (by linarith)
  have hle : ∏ z ∈ T.erase b, f z ≤ (f t) ^ k := by
    calc
      _ ≤ (f t) ^ (T.erase b).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun z zs ↦ ?_) (fun z zs ↦ ?_)
        · obtain ⟨zB, zT⟩ := Finset.mem_erase.mp zs
          have h := hrest z (Finset.mem_of_mem_erase zT) zB
          have hpos : (1 : ℚ) < z := by exact_mod_cast (ht.trans_le h)
          exact div_nonneg (by positivity) (by linarith)
        · obtain ⟨zB, zT⟩ := Finset.mem_erase.mp zs
          exact euler_factor_antitone ht (hrest z (Finset.mem_of_mem_erase zT) zB)
      _ ≤ _ := pow_le_pow_right₀ tOne hcard
  have bpos : (1 : ℚ) < b := by exact_mod_cast hb1
  have hnonneg : 0 ≤ f b := div_nonneg (by positivity) (by linarith)
  have hle' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hnonneg)
    (by norm_num [f] : 0 ≤ f 67280421310721)
  rw [Finset.prod_erase_mul T f bT] at hle'
  change (∏ z ∈ S.erase 67280421310721, f z) * f 67280421310721 ≤ _ at hle'
  rw [Finset.prod_erase_mul S f hQ] at hle'
  simpa only [f, Nat.cast_ofNat, show (67280421310721 : ℚ) - 1 = 67280421310720 by norm_num] using hle'

theorem numerical_limits {S : Finset ℕ} {p : ℕ} (hQ : 67280421310721 ∈ S)
    (hb : 137089 ∈ S ∨ 274177 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (least : ∀ z ∈ S, z ≠ 137089 → p ≤ z) :
    (1 + 1 / 5848 < ∏ z ∈ S, ((z : ℚ) / (z - 1)) →
      S.card ≤ 8 ∧ p ≤ 36655) ∧
    (((∀ z ∈ S, 7927 ≤ z) → 1 + 1 / 11521 < ∏ z ∈ S, ((z : ℚ) / (z - 1))) →
      S.card ≤ 18 ∧ p ≤ 201259) := by
  have fixed (t k : ℕ) (ht : 1 < t) (hp : t ≤ p) (hc : S.card ≤ k + 2) :
      ∏ z ∈ S, ((z : ℚ) / (z - 1)) ≤
      ((t : ℚ) / (t - 1)) ^ k * (137089 / 137088) * (67280421310721 / 67280421310720) := by
    by_cases hB : 137089 ∈ S
    · simpa only [Nat.cast_ofNat, show (137089 : ℚ) - 1 = 137088 by norm_num] using reciprocal_fixed ht hQ hB (by decide) (by decide) hc
        (fun z zs ne ↦ hp.trans (least z zs ne))
    · have hA := hb.resolve_left hB
      have hh := reciprocal_fixed ht hQ hA (by decide) (by decide) hc
        (fun z zs _ ↦ hp.trans (least z zs (fun eq ↦ hB (eq ▸ zs))))
      refine hh.trans ?_
      have tp : (1 : ℚ) < t := by exact_mod_cast ht
      have nn : 0 ≤ ((t : ℚ) / (t - 1)) ^ k := pow_nonneg (div_nonneg (by positivity) (by linarith)) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by norm_num : ((274177 : ℕ) : ℚ) / (274177 - 1) ≤ 137089 / 137088) nn) (by norm_num)
  constructor
  · intro cost
    have hc : S.card ≤ 8 := by
      by_contra! hc
      have he := reciprocal_budget 9 hc hz upper
      linarith only [he, cost]
    refine ⟨hc, ?_⟩
    by_contra! low
    have he := fixed 36656 6 (by decide) low hc
    linarith only [he, cost]
  · intro cost
    have hc : S.card ≤ 18 := by
      by_contra! hc
      have hN7 (z : ℕ) (hzs : z ∈ S) : 7927 ≤ z := by
        have bound := kernel_pointwise_budget hzs hz upper
        omega
      have he := reciprocal_budget 19 hc hz upper
      have hlt := cost hN7
      linarith only [he, hlt]
    refine ⟨hc, ?_⟩
    by_contra! low
    have hN7 (z : ℕ) (zs : z ∈ S) : 7927 ≤ z := by
      by_cases eb : z = 137089
      · omega
      · have := least z zs eb
        omega
    have he := fixed 201260 16 (by decide) low hc
    have hlt := cost hN7
    linarith only [he, hlt]

theorem least_prime_limits {S : Finset ℕ} {n : ℕ} (hQ : 67280421310721 ∈ S)
    (hb : 137089 ∈ S ∨ 274177 ∈ S) (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (out : ¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → 1 + 1 / 5848 < ∏ z ∈ S, ((z : ℚ) / (z - 1)))
    (inside : (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → (∀ z ∈ S, 7927 ≤ z) →
      1 + 1 / 11521 < ∏ z ∈ S, ((z : ℚ) / (z - 1))) :
    3 ≤ S.card ∧ S.card ≤ 18 ∧ ∃ p ∈ S, 3151 ≤ p ∧ p ≤ 201259 ∧ p ≠ 137089 ∧
      (∀ z ∈ S, z ≠ 137089 → p ≤ z) ∧
      (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) := by
  let T := S.erase 137089
  have Qmem : 67280421310721 ∈ T := Finset.mem_erase.mpr ⟨by decide, hQ⟩
  have hne : T.Nonempty := ⟨_, Qmem⟩
  let p := T.min' hne
  have pT : p ∈ T := Finset.min'_mem T hne
  obtain ⟨pB, pS⟩ := Finset.mem_erase.mp pT
  have least (z : ℕ) (zs : z ∈ S) (zB : z ≠ 137089) : p ≤ z :=
    Finset.min'_le T z (Finset.mem_erase.mpr ⟨zB, zs⟩)
  obtain ⟨limitsOut, limitsIn⟩ := numerical_limits hQ hb hz upper least
  have whenOut := fun hh ↦ limitsOut (out hh)
  have universal : S.card ≤ 18 ∧ p ≤ 201259 := by
    by_cases hh : 7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n
    · exact limitsIn (inside hh)
    · obtain ⟨c, m⟩ := whenOut hh
      exact ⟨c.trans (by decide), m.trans (by decide)⟩
  obtain ⟨b, bS, val⟩ : ∃ b ∈ S, b = 137089 ∨ b = 274177 := by
    rcases hb with h | h
    · exact ⟨137089, h, Or.inl rfl⟩
    · exact ⟨274177, h, Or.inr rfl⟩
  have pu := universal.2
  have pb : p ≠ b := by rcases val with rfl | rfl <;> omega
  have pq : p ≠ 67280421310721 := by omega
  have bq : b ≠ 67280421310721 := by rcases val with rfl | rfl <;> decide
  have subset : ({p,b,67280421310721} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro pS ⟨bS, hQ⟩
  have three : 3 ≤ S.card := by simpa [pb, pq, bq] using Finset.card_le_card subset
  have point := kernel_pointwise_budget pS hz upper
  exact ⟨three, universal.1, p, pS, by omega, pu, pB, least, whenOut⟩

/-- If every leaf in one odd-part fiber starts beyond T, the separation
by a factor of four bounds its whole product. -/
private theorem fiber_from {u T : ℕ} (cut : 4 ≤ T) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (hmin : ∀ q ∈ Q, T ≤ q+1) :
    ∏ q ∈ Q, (((q : ℚ)+1) / ((q : ℚ)-1)) ≤ 1 + 8 / (3*(T : ℚ)-8) := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  refine (quad_tail Q.card Q T rfl cut hmin hq4).trans (le_of_eq ?_)
  have t : (4 : ℚ) ≤ T := by exact_mod_cast cut
  field_simp [show (3*(T:ℚ)-8) ≠ 0 by linarith]
  ring

-- Generalize Erdos1052C11.nleaf3 by @adammcarter to a separate weight for each fiber.
private theorem weighted_leaves {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (W : ℕ → ℚ) (nonneg : ∀ u, 3 ≤ u → 0 ≤ W u)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (W u) ≤ D)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N)
    (fiber : ∀ u : ℕ, 3 ≤ u → u % 3 ≠ 0 → ∀ Q : Finset ℕ, Q ⊆ L →
      (∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2^k*u) →
      ∏ q ∈ Q, (((q : ℚ)+1) / ((q : ℚ)-1)) ≤ 1 + W u) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, 0 ≤ W u := fun u hu' ↦ nonneg u (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (W u))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber u (h3 u hu').1 (h3 u hu').2.1 _ (Finset.filter_subset _ _) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (W u)) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (W u)) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (W u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

private theorem mass_away {S U : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hN : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    {w : ℚ} (w0 : 0 ≤ w) :
    let weight (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
    ∑ u ∈ U, (if u = p then w else weight u) ≤ w + 4 / 3 * (7866 / 7862) *
      ((∏ z ∈ S, ((z : ℚ)/(z-1))) - 1 - 1 / (p : ℚ)) := by
  let weight (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let V := U.erase p
  have p1 := (hN p hp).1.one_lt
  have pV : p ∉ V := Finset.notMem_erase _ _
  have sub : V ⊆ U := Finset.erase_subset _ _
  have oneV : 1 ∉ V := fun h ↦ (smooth _ (sub h)).2.1 rfl
  have one : 1 ∉ insert p V := by simpa [ne_of_lt p1] using oneV
  have hs := smooth_recip S (fun r hr ↦ (hN r hr).1) (insert 1 (insert p V)) (fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero, fun r hr dr ↦ False.elim (hr.ne_one (Nat.eq_one_of_dvd_one dr))⟩
    rcases Finset.mem_insert.mp hu with ep | hv
    · subst u
      exact ⟨(hN p hp).1.ne_zero, fun r hr dr ↦ (Nat.prime_dvd_prime_iff_eq hr (hN p hp).1).mp dr ▸ hp⟩
    · exact ⟨(smooth u (sub hv)).1, (smooth u (sub hv)).2.2⟩)
  rw [Finset.sum_insert one, Finset.sum_insert pV] at hs
  simp only [Nat.cast_one, div_one] at hs
  have sum : ∑ u ∈ V, weight u ≤ 4 / 3 * (7866 / 7862) * (∑ u ∈ V, 1 / (u : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hv ↦ ?_
    obtain ⟨u0,u1,hfac⟩ := smooth u (sub hv)
    have large := ((hN _ (hfac _ (Nat.minFac_prime u1) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero u0))
    have hh := xw_le (c := 2622) (by decide) large
    norm_num [weight] at hh ⊢
    exact hh
  have total : ∑ u ∈ U, (if u = p then w else weight u) ≤ w + ∑ u ∈ V, weight u := by
    have off : ∑ u ∈ V, (if u = p then w else weight u) = ∑ u ∈ V, weight u :=
      Finset.sum_congr rfl (fun u hu ↦ if_neg (Finset.ne_of_mem_erase hu))
    by_cases mem : p ∈ U
    · have eq := Finset.sum_erase_add U (fun u ↦ if u = p then w else weight u) mem
      change (∑ u ∈ V, (if u = p then w else weight u)) + (if p = p then w else weight p) = _ at eq
      rw [off, if_pos rfl] at eq
      linarith only [eq]
    · have same : V = U := Finset.erase_eq_of_notMem mem
      rw [same] at off ⊢
      linarith only [off, w0]
  linarith only [hs, sum, total]

private theorem surplus_eq (F : ℚ) {p : ℕ} (hp : 1 < p) :
    (p : ℚ)/(p-1)*F - 1 - 1/(p : ℚ) = (F-1)*((p : ℚ)/(p-1)) + 1/((p : ℚ)*(p-1)) := by
  have pos : (1 : ℚ) < p := by exact_mod_cast hp
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ)-1 ≠ 0 by linarith]
  ring

private theorem surplus_le {F : ℚ} (hF : 1 ≤ F) {p : ℕ} (hp : 3151 ≤ p) :
    (F-1)*((p : ℚ)/(p-1)) + 1/((p : ℚ)*(p-1)) ≤ (F-1)*((3151 : ℚ)/(3151-1)) + 1/((3151 : ℚ)*(3151-1)) := by
  have lb : (3151 : ℚ) ≤ p := by exact_mod_cast hp
  apply add_le_add (mul_le_mul_of_nonneg_left (euler_factor_antitone (by decide : 1 < 3151) hp) (by linarith))
  apply one_div_le_one_div_of_le (by norm_num)
  gcongr

/-- If the rest of the smooth integers account for too little weight, the
fiber with odd part p must contain a simple prime below T. -/
private theorem force_partner {S : Finset ℕ} {eligible : ℕ → Prop} {p b T : ℕ} {δ : ℚ}
    (shape : S = {p, b, 67280421310721}) (pS : p ∈ S)
    (hN : ∀ r ∈ S, r.Prime ∧ 2622 ≤ r)
    (low : 3151 ≤ p) (pb : p ≠ b) (pQ : p ≠ 67280421310721) (bQ : b ≠ 67280421310721)
    (fixedPos : 1 ≤ (b : ℚ)/(b-1)*(67280421310721/67280421310720))
    (floorT : 4 ≤ T) (ceilT : T ≤ 25208) (smallD : 4 / 3 * (7866 / 7862) * δ < 1)
    (budget : 8 / (3*(T : ℚ)-8) + 4 / 3 * (7866 / 7862) *
      (fun (factor : ℚ) (t : ℕ) ↦ (factor-1)*((t : ℚ)/(t-1)) + 1/((t : ℚ)*(t-1))) ((b : ℚ)/(b-1)*(67280421310721/67280421310720)) 3151 ≤ 4 / 3 * (7866 / 7862) * δ)
    (needed : ¬ (∀ L : Finset ℕ, (∀ q ∈ L, eligible q) →
        (∀ q ∈ L, 2 ∣ q+1 ∧ (q+1)%3 = 2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
        ∏ q ∈ L, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-((4 / 3 * (7866 / 7862) * δ))))) :
    let q := if p % 3 = 1 then 2*p-1 else 4*p-1
    eligible q ∧ q+1 < T := by
  let q := if p % 3 = 1 then 2*p-1 else 4*p-1
  change eligible q ∧ q+1 < T
  by_contra absent
  apply needed
  intro L hL leaves
  let weight (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let w : ℚ := 8 / (3*(T : ℚ)-8)
  have tpos : (4 : ℚ) ≤ T := by exact_mod_cast floorT
  have w0 : 0 ≤ w := div_nonneg (by norm_num) (by linarith)
  let F : ℚ := (b : ℚ)/(b-1)*(67280421310721/67280421310720)
  have product : ∏ z ∈ S, ((z : ℚ)/(z-1)) = (p : ℚ)/(p-1)*F := by
    rw [shape, Finset.prod_insert (by simp [pb,pQ]), Finset.prod_pair bQ]
    norm_num [F]
  have rest : (∏ z ∈ S, ((z : ℚ)/(z-1))) - 1 - 1/(p : ℚ) ≤ (F-1)*((3151 : ℚ)/(3151-1)) + 1/((3151 : ℚ)*(3151-1)) := by
    rw [product, surplus_eq F (by omega)]
    exact surplus_le fixedPos low
  refine weighted_leaves (fun r rs ↦ ⟨(hN r rs).1, (by have := (hN r rs).2; omega)⟩)
    _ smallD (fun u ↦ if u = p then w else weight u) ?_ ?_ L leaves ?_
  · intro u hu
    by_cases e : u = p
    · simpa only [if_pos e] using w0
    · have pos : (3 : ℚ) ≤ u := by exact_mod_cast hu
      simp only [if_neg e, weight]
      split <;> exact div_nonneg (by norm_num) (by linarith)
  · intro U smooth
    have mass := mass_away pS hN smooth w0
    exact mass.trans ((add_le_add_right (mul_le_mul_of_nonneg_left rest (by norm_num : (0:ℚ) ≤ 4/3*(7866/7862))) w).trans budget)
  · intro u hu residue R sub fiber
    by_cases e : u = p
    · subst u
      rw [if_pos rfl]
      apply fiber_from floorT R fiber
      intro x hx
      by_contra! lt
      obtain ⟨mod3, k, hk, eq⟩ := fiber x hx
      have ksmall : k < 3 := by
        by_contra! high
        have large := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) high)
        change 8*p ≤ 2^k*p at large
        omega
      have key : x = q := by
        dsimp [q]
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num at eq <;> split <;> omega
      exact absent ⟨key ▸ hL x (sub hx), key ▸ lt⟩
    · rw [if_neg e]
      exact fiber3 hu residue R fiber

private theorem third_prime_floor {p b : ℕ} {S : Finset ℕ}
    (eq : S = {p,b,67280421310721}) (lo : 3151 ≤ p) (hi : p ≤ 15000)
    (fixed : b = 137089 ∨ b = 274177)
    (upper : ∏ r ∈ S, (((r : ℚ)+1)/((r:ℚ)-2-S.card)) ≤ 2101/2097) :
    (if b = 137089 then 3225 else 3188) ≤ p := by
  have pb : p ≠ b := by omega
  have pQ : p ≠ 67280421310721 := by omega
  have bQ : b ≠ 67280421310721 := by omega
  have len : S.card = 3 := by simp [eq, pb, pQ, bQ]
  rw [len, eq, Finset.prod_insert (by simp [pb,pQ]), Finset.prod_pair bQ] at upper
  have low : (3151 : ℚ) ≤ p := by exact_mod_cast lo
  have pos : 0 < (p : ℚ)-2-3 := by linarith
  rcases fixed with rfl | rfl
  · have a := (div_le_iff₀ pos).mp ((le_div_iff₀ (by norm_num :
        0 < (((137089:ℚ)+1)/(137089-2-3))*((67280421310721+1)/(67280421310721-2-3)))).mpr upper)
    exact_mod_cast (show (3224:ℚ) < p by linarith only [a])
  · have a := (div_le_iff₀ pos).mp ((le_div_iff₀ (by norm_num :
        0 < (((274177:ℚ)+1)/(274177-2-3))*((67280421310721+1)/(67280421310721-2-3)))).mpr upper)
    exact_mod_cast (show (3187:ℚ) < p by linarith only [a])

set_option maxHeartbeats 800000 in
theorem partner_test {n p b : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hz : ∀ r ∈ S, 128 ≤ r ∧ S.card+3 ≤ r)
    (upper : ∏ r ∈ S, (((r : ℚ)+1)/((r:ℚ)-2-S.card)) ≤ 2101/2097)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (known : 5 ∣ n ∧ 19 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n)
    (ha : 20 ≤ padicValNat 2 n) (shape : S = {p,b,67280421310721})
    (low : 3151 ≤ p) (high : p ≤ 15000) (fixed : b = 137089 ∨ b = 274177) :
    let q := if p%3 = 1 then 2*p-1 else 4*p-1
    q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧
      q+1 < (if 7927 ∣ n ∧ ¬ 7927^2 ∣ n then
        (if b = 137089 then 25179 else 24073) else (if b = 137089 then 12222 else 11955)) := by
  let q := if p%3 = 1 then 2*p-1 else 4*p-1
  have pS : p ∈ S := by simp [shape]
  have hN (r : ℕ) (rs : r ∈ S) : r.Prime ∧ 2622 ≤ r := by
    refine ⟨((hS r).mp rs).1, ?_⟩
    rw [shape] at rs
    simp only [Finset.mem_insert, Finset.mem_singleton] at rs
    rcases rs with rfl | rfl | rfl
    · exact (by decide : 2622 ≤ 3151).trans low
    · rcases fixed with rfl | rfl <;> decide
    · decide
  have pb : p ≠ b := by clear * - high fixed; omega
  have pQ : p ≠ 67280421310721 := by clear * - high; omega
  have bQ : b ≠ 67280421310721 := by rcases fixed with rfl | rfl <;> decide
  obtain ⟨out, inside⟩ := required_leaf h hS hz upper small known ha
  by_cases simple : 7927 ∣ n ∧ ¬ 7927^2 ∣ n
  · rcases fixed with rfl | rfl
    · simp only [if_pos simple]
      obtain ⟨⟨prime, odd, divides, outside⟩, bound⟩ := force_partner (T := 25179) shape pS hN low pb pQ bQ
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (inside simple)
      exact ⟨prime, divides, fun sq ↦ outside ((hS _).mpr ⟨prime,odd,sq⟩), bound⟩
    · simp only [if_pos simple]
      obtain ⟨⟨prime, odd, divides, outside⟩, bound⟩ := force_partner (T := 24073) shape pS hN low pb pQ bQ
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (inside simple)
      exact ⟨prime, divides, fun sq ↦ outside ((hS _).mpr ⟨prime,odd,sq⟩), bound⟩
  · rcases fixed with rfl | rfl
    · simp only [if_neg simple]
      obtain ⟨⟨prime, odd, divides, outside⟩, bound⟩ := force_partner (T := 12222) shape pS hN low pb pQ bQ
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (out simple)
      exact ⟨prime, divides, fun sq ↦ outside ((hS _).mpr ⟨prime,odd,sq⟩), bound⟩
    · simp only [if_neg simple]
      obtain ⟨⟨prime, odd, divides, outside⟩, bound⟩ := force_partner (T := 11955) shape pS hN low pb pQ bQ
        (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (out simple)
      exact ⟨prime, divides, fun sq ↦ outside ((hS _).mpr ⟨prime,odd,sq⟩), bound⟩

end PrimeKernelBudget

namespace Triple

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding main H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def smallPrimes : List ℕ := [2, 3, 5, 7, 19, 31, 223, 991, 1783]

/-- A prime above this cutoff can only recur if it is one of the fixed primes. -/
private def outsideTriple (r : ℕ) : Prop :=
  15000 < r ∧ r ≠ 137089 ∧ r ≠ 274177 ∧ r ≠ 67280421310721

private instance (r : ℕ) : Decidable (outsideTriple r) := by unfold outsideTriple; infer_instance

private theorem triple_shape {S : Finset ℕ} {p b : ℕ}
    (hp : p ∈ S) (hQ : 67280421310721 ∈ S) (hb : b ∈ S)
    (size : S.card = 3) (p0 : 3151 ≤ p) (pU : p ≤ 201259) (pB : p ≠ 137089)
    (fixed : b = 137089 ∨ b = 274177)
    (thick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S = {p, b, 67280421310721} ∧ p ≤ 15000 := by
  have pb : p ≠ b := by omega
  have bQ : b ≠ 67280421310721 := by omega
  have pQ : p ≠ 67280421310721 := by omega
  have sub : ({p, b, 67280421310721} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hQ))
  have eq := (Finset.eq_of_subset_of_card_le sub (by simp [size, pb, pQ, bQ])).symm
  refine ⟨eq, ?_⟩
  by_contra! low
  have pbig : (15000 : ℚ) ≤ p := by exact_mod_cast low.le
  have cap : 5 / (p : ℚ) ≤ 5 / 15000 := by gcongr
  rw [eq, Finset.prod_insert (by simp [pb, pQ]), Finset.prod_pair bQ] at thick
  rcases fixed with rfl | rfl <;> norm_num at thick <;> linarith only [cap, thick]

/-- An exclusion can propagate backwards from a forbidden divisor of r+1
when the triple shape guarantees that r would occur with multiplicity one. -/
private inductive Blocked : ℕ → Prop where
  | small {q} (hp : q.Prime) (hlo : q < 1899) (bad : q ∉ smallPrimes) : Blocked q
  | step {p q} (hp : p.Prime) (outside : outsideTriple p) (hq : q.Prime)
      (odd : ¬ q ∣ 2) (edge : q ∣ p + 1) (next : Blocked q) : Blocked p
  | saturated {p} (hp : p.Prime) (outside : outsideTriple p)
      (edge : 3 ∣ p + 1 ∨ 5 ∣ p + 1) : Blocked p

private theorem blocked_absent {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hz : ∀ r ∈ S, 128 ≤ r) (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (shape : ∀ r, outsideTriple r → r ∉ S)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q ∈ smallPrimes)
    {q : ℕ} (cert : Blocked q) : ¬ q ∣ n := by
  obtain ⟨K, K', P, hP, hK, _, _, E, hm⟩ := setup7 h hS h2
  obtain ⟨_, _, uniqueParent, _⟩ := facts hP hK E
  have under {r : ℕ} (lt : r < 128) : r ∉ S := fun hr ↦ (not_le.mpr lt) (hz _ hr)
  have m5 := (hm 5).mpr ⟨by decide, by decide, h5, under (by decide)⟩
  have m19 := (hm 19).mpr ⟨by decide, by decide, h19, under (by decide)⟩
  induction cert with
  | small prime lt bad => exact fun hd ↦ bad (small _ prime hd lt)
  | @step p q hp out hq odd edge next ih =>
    intro hd
    have ns := shape _ out
    have lt := out.1
    have pos := hp.factorization_pos_of_dvd h.2.ne' hd
    have one : n.factorization p = 1 := by
      by_contra! hh
      exact ns ((hS p).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
    apply ih (component_factor h hp hd hq odd ?_)
    simpa only [one, pow_one] using edge
  | @saturated p hp out edge =>
    intro hd
    have lt := out.1
    have pm := (hm p).mpr ⟨hp, by omega, hd, shape p out⟩
    rcases edge with e | e
    · have eq := uniqueParent 3 (by decide) (by decide) (under (by decide)) p pm 5 m5 e (by decide)
      omega
    · have eq := uniqueParent 5 (by decide) (by decide) (under (by decide)) p pm 19 m19 e (by decide)
      omega

/-- Two different prime-power components cannot both supply a prime that occurs once. -/
private theorem disjoint_components {n x y q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (hy : y.Prime) (dx : x ∣ n) (dy : y ∣ n) (xy : x ≠ y)
    (odd : (q^2).Coprime 2) (once : ¬ q^2 ∣ n)
    (source : q ∣ x ^ n.factorization x + 1) : ¬ q ∣ y ^ n.factorization y + 1 := by
  intro target
  have sub : ({x, y} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨hx, dx, h.2.ne'⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hy, dy, h.2.ne'⟩))
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun t ↦ 1 + t ^ n.factorization t) sub
  rw [Finset.prod_pair xy, prod_eq_two_mul h] at hh
  apply once (odd.dvd_of_dvd_mul_left ?_)
  rw [pow_two]
  exact (mul_dvd_mul (by simpa [add_comm] using source) (by simpa [add_comm] using target)).trans hh

private theorem double_step {e d : ℕ} (hd : d ∣ e)
    (exclude : ∀ k : ℕ, e ≠ d * (2*k+1)) : 2*d ∣ e := by
  obtain ⟨k, rfl⟩ := hd
  by_cases hk : Even k
  · obtain ⟨t, ht⟩ := hk
    exact ⟨t, by rw [ht]; ring⟩
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hk
    exact False.elim (exclude t (by rw [ht]))

private theorem excluded_component {n p q d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (base : q ∣ p^d + 1) (absent : ¬ q ∣ n) :
    ∀ k : ℕ, n.factorization p ≠ d * (2*k+1) := by
  intro k ek
  apply absent (component_factor h hp hd hq hq2 ?_)
  have hh := (show Odd (2*k+1) from ⟨k, rfl⟩).nat_add_dvd_pow_add_pow (p^d) 1
  rw [one_pow, ← pow_mul, ← ek] at hh
  exact base.trans hh

/-- Evaluate modular powers by repeated squaring with a bound on the exponent bit length. -/
private def residue (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f+1, k => let t := residue a m f (k/2); (t*t*a^(k%2)) % m

private theorem residue_eq (a m f k : ℕ) (hk : k < 2^f) : residue a m f k = a^k % m := by
  induction f generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, residue]
  | succ f ih =>
    rw [pow_succ] at hk
    have half : k / 2 < 2^f := by omega
    have split : k / 2 + k / 2 + k % 2 = k := by omega
    simp only [residue, ih _ half]
    calc
      _ = (a^(k/2)*a^(k/2)*a^(k%2)) % m :=
        ((Nat.mod_modEq _ m).mul (Nat.mod_modEq _ m)).mul_right _
      _ = _ := by rw [← pow_add, ← pow_add, split]

private theorem lucas_factors {p g f : ℕ} (L : List (ℕ × ℕ))
    (large : 1 < p) (size : p ≤ 2^f)
    (prod : p-1 = (L.map (fun t ↦ t.1^t.2)).prod)
    (primes : ∀ t ∈ L, t.1.Prime)
    (checks : residue g p f (p-1) = 1 % p ∧
      L.all (fun t ↦ residue g p f ((p-1)/t.1) != 1 % p) = true) : p.Prime := by
  have runs (k : ℕ) (hk : k ≤ p-1) : ((g : ZMod p)^k) = ((residue g p f k : ℕ) : ZMod p) := by
    rw [residue_eq _ _ _ _ (by omega), ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (g : ZMod p)
  · rw [runs _ le_rfl, checks.1, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd
    rw [prod] at hd
    obtain ⟨v, mem, dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    have eq := (Nat.prime_dvd_prime_iff_eq hq (primes t ht)).mp (hq.dvd_of_dvd_pow dv)
    have test := List.all_eq_true.mp checks.2 t ht
    simp only [bne_iff_ne] at test
    rw [eq, runs _ (Nat.div_le_self _ _)]
    apply zmod_ne_one
    have bound : (p-1)/t.1 < 2^f := by have := Nat.div_le_self (p-1) t.1; omega
    simpa only [residue_eq g p f _ bound, Nat.mod_mod] using test

/- The listed Lucas witnesses certify primality using the prime factors of each predecessor. -/
private theorem prime_2794657 : Nat.Prime 2794657 := by
  apply lucas_factors (g := 7) (f := 22) [(2, 5), (3, 1), (43, 1), (677, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_3093913 : Nat.Prime 3093913 := by
  apply lucas_factors (g := 5) (f := 22) [(2, 3), (3, 2), (97, 1), (443, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_4356449 : Nat.Prime 4356449 := by
  apply lucas_factors (g := 3) (f := 23) [(2, 5), (136139, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> norm_num
  · decide

private theorem prime_12375653 : Nat.Prime 12375653 := by
  apply lucas_factors (g := 2) (f := 24) [(2, 2), (3093913, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact (by norm_num)
    · exact prime_3093913
  · decide

private theorem prime_28225793 : Nat.Prime 28225793 := by
  apply lucas_factors (g := 5) (f := 25) [(2, 8), (7, 1), (19, 1), (829, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_69625553 : Nat.Prime 69625553 := by
  apply lucas_factors (g := 3) (f := 27) [(2, 4), (1499, 1), (2903, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_80410609 : Nat.Prime 80410609 := by
  apply lucas_factors (g := 7) (f := 27) [(2, 4), (3, 2), (47, 1), (109, 2)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_82131713 : Nat.Prime 82131713 := by
  apply lucas_factors (g := 5) (f := 27) [(2, 8), (13, 1), (23, 1), (29, 1), (37, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_117844303 : Nat.Prime 117844303 := by
  apply lucas_factors (g := 3) (f := 27) [(2, 1), (3, 1), (1951, 1), (10067, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_247513061 : Nat.Prime 247513061 := by
  apply lucas_factors (g := 2) (f := 28) [(2, 2), (5, 1), (12375653, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_12375653
  · decide

private theorem prime_1220527873 : Nat.Prime 1220527873 := by
  apply lucas_factors (g := 5) (f := 31) [(2, 8), (3, 3), (29, 1), (6089, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_1284796417 : Nat.Prime 1284796417 := by
  apply lucas_factors (g := 5) (f := 31) [(2, 12), (3, 1), (19, 1), (5503, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_2569592833 : Nat.Prime 2569592833 := by
  apply lucas_factors (g := 10) (f := 32) [(2, 13), (3, 1), (19, 1), (5503, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem prime_2733960707 : Nat.Prime 2733960707 := by
  apply lucas_factors (g := 2) (f := 32) [(2, 1), (17, 1), (80410609, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_80410609
  · decide

set_option maxRecDepth 8192 in
private theorem prime_7769899009 : Nat.Prime 7769899009 := by
  apply lucas_factors (g := 13) (f := 33) [(2, 14), (3, 2), (23, 1), (29, 1), (79, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

set_option maxRecDepth 8192 in
private theorem prime_180418155521 : Nat.Prime 180418155521 := by
  apply lucas_factors (g := 3) (f := 38) [(2, 10), (5, 1), (47, 1), (239, 1), (3137, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

set_option maxRecDepth 8192 in
private theorem prime_565448994286883713 : Nat.Prime 565448994286883713 := by
  apply lucas_factors (g := 7) (f := 59) [(2, 7), (3, 5), (261101, 1), (69625553, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_69625553
  · decide

set_option maxRecDepth 8192 in
private theorem prime_36713210266033084673 : Nat.Prime 36713210266033084673 := by
  apply lucas_factors (g := 3) (f := 65) [(2, 8), (7, 1), (19, 1), (247513061, 1), (4356449, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_247513061
    · exact prime_4356449
  · decide

set_option maxRecDepth 8192 in
private theorem prime_60299259845689822028046342401 : Nat.Prime 60299259845689822028046342401 := by
  apply lucas_factors (g := 6) (f := 96) [(2, 8), (5, 2), (11, 1), (17, 2), (2733960707, 1), (9199, 1), (117844303, 1)] (by decide) (by decide) (by decide)
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_2733960707
    · exact (by norm_num)
    · exact prime_117844303
  · decide

private theorem blocked_17 : Blocked 17 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_119101 : Blocked 119101 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_17

private theorem blocked_238201 : Blocked 238201 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_119101

private theorem blocked_476401 : Blocked 476401 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_238201

private theorem blocked_449 : Blocked 449 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_227 : Blocked 227 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_310081 : Blocked 310081 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_227

private theorem blocked_257 : Blocked 257 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_41 : Blocked 41 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_28225793 : Blocked 28225793 :=
  .step prime_28225793 (by decide) (by norm_num) (by decide) (by decide) blocked_41

private theorem blocked_61 : Blocked 61 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_565448994286883713 : Blocked 565448994286883713 :=
  .step prime_565448994286883713 (by decide) (by norm_num) (by decide) (by decide) blocked_61

private theorem blocked_97 : Blocked 97 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_193 : Blocked 193 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_11 : Blocked 11 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_180418155521 : Blocked 180418155521 :=
  .step prime_180418155521 (by decide) (by norm_num) (by decide) (by decide) blocked_11

private theorem blocked_163 : Blocked 163 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_170497 : Blocked 170497 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_163

private theorem blocked_13 : Blocked 13 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_18433 : Blocked 18433 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_13

private theorem blocked_1318913 : Blocked 1318913 :=
  .saturated (by norm_num) (by decide) (by decide)

private theorem blocked_1397329 : Blocked 1397329 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_11

private theorem blocked_2794657 : Blocked 2794657 :=
  .step prime_2794657 (by decide) (by norm_num) (by decide) (by decide) blocked_1397329

private theorem blocked_1123 : Blocked 1123 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_168449 : Blocked 168449 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_1123

private theorem blocked_23041 : Blocked 23041 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_41

private theorem blocked_76801 : Blocked 76801 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_11

private theorem blocked_1284796417 : Blocked 1284796417 :=
  .step prime_1284796417 (by decide) (by norm_num) (by decide) (by decide) blocked_41

private theorem blocked_2569592833 : Blocked 2569592833 :=
  .step prime_2569592833 (by decide) prime_1284796417 (by decide) (by decide) blocked_1284796417

private theorem blocked_473089 : Blocked 473089 :=
  .saturated (by norm_num) (by decide) (by decide)

private theorem blocked_946177 : Blocked 946177 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_473089

private theorem blocked_7769899009 : Blocked 7769899009 :=
  .step prime_7769899009 (by decide) (by norm_num) (by decide) (by decide) blocked_227

private theorem blocked_769 : Blocked 769 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_286721 : Blocked 286721 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_17

private theorem blocked_71 : Blocked 71 :=
  .small (by norm_num) (by decide) (by decide)

private theorem blocked_1489153 : Blocked 1489153 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_71

private theorem blocked_60299259845689822028046342401 : Blocked 60299259845689822028046342401 :=
  .saturated prime_60299259845689822028046342401 (by decide) (by decide)

private theorem blocked_544001 : Blocked 544001 :=
  .saturated (by norm_num) (by decide) (by decide)

private theorem blocked_36713210266033084673 : Blocked 36713210266033084673 :=
  .saturated prime_36713210266033084673 (by decide) (by decide)

private theorem blocked_264961 : Blocked 264961 :=
  .step (by norm_num) (by decide) (by norm_num) (by decide) (by decide) blocked_17

private theorem blocked_115079 : Blocked 115079 :=
  .saturated (by norm_num) (by decide) (by decide)

private theorem blocked_1220527873 : Blocked 1220527873 :=
  .step prime_1220527873 (by decide) (by norm_num) (by decide) (by decide) blocked_115079

private theorem blocked_82131713 : Blocked 82131713 :=
  .saturated prime_82131713 (by decide) (by decide)

private theorem divides_power_plus {p q d f : ℕ} (bound : d < 2^f)
    (test : (residue p q f d + 1) % q = 0) : q ∣ p^d+1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  rw [residue_eq _ _ _ _ bound, Nat.mod_add_mod] at test
  exact test

private theorem seed_lift {a d : ℕ} (ha : a % 128 = 64)
    (co : Nat.Coprime 64 d) (hd : d ∣ a) : 2^(64*d)+1 ∣ 2^a+1 := by
  obtain ⟨k, hk⟩ := co.mul_dvd_of_dvd_of_dvd (by omega) hd
  have ho : Odd k := by
    by_contra hn
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hn
    have hh : 128 ∣ a := ⟨d*j, by rw [hk, hj]; ring⟩
    omega
  rw [hk]
  exact odd_mult ho

-- If 8 is the exact power of two in the multiplicity of Q, successively
-- forcing 476401, 238201 and 119101 would force the excluded prime 17.
private theorem powers_Q {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hn : 67280421310721 ∣ n) (h8 : 8 ∣ n.factorization 67280421310721)
    (ban : ∀ q, Blocked q → ¬ q ∣ n)
    : 256 ∣ n.factorization 67280421310721 := by
  have lift {q d : ℕ} (hq : q.Prime) (odd : ¬ q ∣ 2) (cert : Blocked q)
      (edge : q ∣ 67280421310721^d+1) (prev : d ∣ n.factorization 67280421310721) :
      2*d ∣ n.factorization 67280421310721 :=
    double_step prev (excluded_component h prime_67280421310721 hn hq odd edge (ban _ cert))
  have h16 := lift (d := 8) (by norm_num) (by decide) blocked_476401 (divides_power_plus (f := 4) (by decide) (by decide)) h8
  have h32 := lift (d := 16) (by norm_num) (by decide) blocked_449 (divides_power_plus (f := 5) (by decide) (by decide)) h16
  have h64 := lift (d := 32) (by norm_num) (by decide) blocked_310081 (divides_power_plus (f := 6) (by decide) (by decide)) h32
  have h128 := lift (d := 64) (by norm_num) (by decide) blocked_257 (divides_power_plus (f := 7) (by decide) (by decide)) h64
  have h256 := lift (d := 128) prime_28225793 (by decide) blocked_28225793 (divides_power_plus (f := 8) (by decide) (by decide)) h128
  exact h256

private theorem powers_A {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hn : 274177 ∣ n) (h8 : 8 ∣ n.factorization 274177)
    (ban : ∀ q, Blocked q → ¬ q ∣ n)
    : 2048 ∣ n.factorization 274177 := by
  have lift {q d : ℕ} (hq : q.Prime) (odd : ¬ q ∣ 2) (cert : Blocked q)
      (edge : q ∣ 274177^d+1) (prev : d ∣ n.factorization 274177) :
      2*d ∣ n.factorization 274177 :=
    double_step prev (excluded_component h (by norm_num) hn hq odd edge (ban _ cert))
  have h16 := lift (d := 8) prime_565448994286883713 (by decide) blocked_565448994286883713 (divides_power_plus (f := 4) (by decide) (by decide)) h8
  have h32 := lift (d := 16) (by norm_num) (by decide) blocked_97 (divides_power_plus (f := 5) (by decide) (by decide)) h16
  have h64 := lift (d := 32) (by norm_num) (by decide) blocked_193 (divides_power_plus (f := 6) (by decide) (by decide)) h32
  have h128 := lift (d := 64) (by norm_num) (by decide) blocked_257 (divides_power_plus (f := 7) (by decide) (by decide)) h64
  have h256 := lift (d := 128) prime_180418155521 (by decide) blocked_180418155521 (divides_power_plus (f := 8) (by decide) (by decide)) h128
  have h512 := lift (d := 256) (by norm_num) (by decide) blocked_170497 (divides_power_plus (f := 9) (by decide) (by decide)) h256
  have h1024 := lift (d := 512) (by norm_num) (by decide) blocked_18433 (divides_power_plus (f := 10) (by decide) (by decide)) h512
  have h2048 := lift (d := 1024) (by norm_num) (by decide) blocked_1318913 (divides_power_plus (f := 11) (by decide) (by decide)) h1024
  exact h2048

private theorem powers_B {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hn : 137089 ∣ n) (h8 : 8 ∣ n.factorization 137089)
    (ban : ∀ q, Blocked q → ¬ q ∣ n)
    (noA : ¬ 274177 ∣ 137089 ^ n.factorization 137089 + 1)
    : 8192 ∣ n.factorization 137089 := by
  have lift {q d : ℕ} (hq : q.Prime) (odd : ¬ q ∣ 2) (cert : Blocked q)
      (edge : q ∣ 137089^d+1) (prev : d ∣ n.factorization 137089) :
      2*d ∣ n.factorization 137089 :=
    double_step prev (excluded_component h (by norm_num) hn hq odd edge (ban _ cert))
  have h16 := lift (d := 8) prime_2794657 (by decide) blocked_2794657 (divides_power_plus (f := 4) (by decide) (by decide)) h8
  have h32 := lift (d := 16) (by norm_num) (by decide) blocked_97 (divides_power_plus (f := 5) (by decide) (by decide)) h16
  have h64 := lift (d := 32) (by norm_num) (by decide) blocked_168449 (divides_power_plus (f := 6) (by decide) (by decide)) h32
  -- The seed already supplies 274177. A second contribution would give its square.
  have h128 : 128 ∣ n.factorization 137089 := by
    apply double_step h64
    intro k he
    apply noA
    have hh := (show Odd (2*k+1) from ⟨k, rfl⟩).nat_add_dvd_pow_add_pow (137089^64 : ℕ) 1
    rw [one_pow, ← pow_mul, ← he] at hh
    exact (by decide : 274177 ∣ 137089^64+1).trans hh
  have h256 := lift (d := 128) (by norm_num) (by decide) blocked_257 (divides_power_plus (f := 8) (by decide) (by decide)) h128
  have h512 := lift (d := 256) (by norm_num) (by decide) blocked_23041 (divides_power_plus (f := 9) (by decide) (by decide)) h256
  have h1024 := lift (d := 512) (by norm_num) (by decide) blocked_76801 (divides_power_plus (f := 10) (by decide) (by decide)) h512
  have h2048 := lift (d := 1024) prime_2569592833 (by decide) blocked_2569592833 (divides_power_plus (f := 11) (by decide) (by decide)) h1024
  have h4096 := lift (d := 2048) (by norm_num) (by decide) blocked_946177 (divides_power_plus (f := 12) (by decide) (by decide)) h2048
  have h8192 := lift (d := 4096) prime_7769899009 (by decide) blocked_7769899009 (divides_power_plus (f := 13) (by decide) (by decide)) h4096
  exact h8192

/- When only three odd primes repeat, every prime divisor of the odd part
of the two-adic valuation is at least 41. -/
set_option maxRecDepth 8192 in
-- The factors used for d = 11 and d = 19 are listed in the Cunningham Project,
-- Table 2+(4k), at exponents 704 and 1216. Every certificate is checked below.
-- https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
private theorem seed_sieve {n p b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hz : ∀ r ∈ S, 128 ≤ r) (h5 : 5 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (shape : S = {p, b, 67280421310721}) (fixed : b = 137089 ∨ b = 274177)
    (ban : ∀ q, Blocked q → ¬ q ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r := by
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have noSeed {q d : ℕ} (hq : q.Prime) (odd : ¬ q ∣ 2) (bc : Blocked q)
      (factor : q ∣ 2^(64*d)+1) (co : Nat.Coprime 64 d) (hd : d ∣ a) : False := by
    apply ban _ bc (component_factor h Nat.prime_two h2 hq odd ?_)
    rw [Nat.factorization_def n Nat.prime_two]
    exact factor.trans (seed_lift ha co hd)
  have only {r : ℕ} (rs : r ∈ S) (rm : r % 3 = 2) (ne : r ≠ 67280421310721) : r = p := by
    rw [shape] at rs
    simp only [Finset.mem_insert, Finset.mem_singleton] at rs
    rcases fixed with rfl | rfl <;> omega
  have paired {d t C : ℕ} (co : Nat.Coprime 64 d) (ht : t.Prime) (tm : t % 3 = 2)
      (tQ : t ≠ 67280421310721) (td : t ∣ 2^(64*d)+1)
      (cm : C % 3 = 2) (cd : C ∣ 2^(64*d)+1) (cQ : ¬ 67280421310721 ∣ C)
      (ct : ¬ t ∣ C) (hd : d ∣ a) : False := by
    have lift := seed_lift ha co hd
    obtain ⟨r, hr, rc, rm⟩ := exists_prime_mod3 C cm
    have rt := only (repeated_of_seed_mod_three h hS hz ha h5 hr ((rc.trans cd).trans lift) rm) rm
      (fun eq ↦ cQ (eq ▸ rc))
    have tt := only (repeated_of_seed_mod_three h hS hz ha h5 ht (td.trans lift) tm) tm tQ
    exact ct (tt.symm ▸ rt ▸ rc)
  have extra_13 : ¬ 13 ∣ a :=
    paired (d := 13) (t := 3329) (C := (2^832+1)/(2^64+1)/3329)
      (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have extra_31 : ¬ 31 ∣ a :=
    paired (d := 31) (t := 7937) (C := (2^1984+1)/(2^64+1)/7937)
      (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro r hr hrOdd
  change r ∣ a / 64 at hrOdd
  by_contra! lt
  have ha64 : 64 ∣ a := by dsimp [a]; omega
  have hd : r ∣ a := hrOdd.trans ⟨64, Nat.div_mul_cancel ha64 |>.symm⟩
  have classif : ∀ t : Fin 41, t.val.Prime → t.val ∈ ([2,3,5,7,11,13,17,19,23,29,31,37] : List ℕ) := by decide
  have choices := classif ⟨r, lt⟩ hr
  change r ∈ ([2,3,5,7,11,13,17,19,23,29,31,37] : List ℕ) at choices
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [a] at hrOdd; omega
  · exact noSeed (by norm_num) (by decide) blocked_769 (divides_power_plus (f := 8) (by decide) (by decide)) (by decide) hd
  · exact noSeed (by norm_num) (by decide) blocked_286721 (divides_power_plus (f := 9) (by decide) (by decide)) (by decide) hd
  · exact noSeed (by norm_num) (by decide) blocked_1489153 (divides_power_plus (f := 9) (by decide) (by decide)) (by decide) hd
  · exact noSeed prime_60299259845689822028046342401 (by decide) blocked_60299259845689822028046342401 (divides_power_plus (f := 10) (by decide) (by decide)) (by decide) hd
  · exact extra_13 hd
  · exact noSeed (by norm_num) (by decide) blocked_544001 (divides_power_plus (f := 11) (by decide) (by decide)) (by decide) hd
  · exact noSeed prime_36713210266033084673 (by decide) blocked_36713210266033084673 (divides_power_plus (f := 11) (by decide) (by decide)) (by decide) hd
  · exact noSeed (by norm_num) (by decide) blocked_264961 (divides_power_plus (f := 11) (by decide) (by decide)) (by decide) hd
  · exact noSeed prime_1220527873 (by decide) blocked_1220527873 (divides_power_plus (f := 11) (by decide) (by decide)) (by decide) hd
  · exact extra_31 hd
  · exact noSeed prime_82131713 (by decide) blocked_82131713 (divides_power_plus (f := 12) (by decide) (by decide)) (by decide) hd

theorem triple_consequences {n p b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hz : ∀ r ∈ S, 128 ≤ r) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (ha : padicValNat 2 n % 128 = 64)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hp : p ∈ S) (hQ : 67280421310721 ∈ S) (hb : b ∈ S)
    (p0 : 3151 ≤ p) (pU : p ≤ 201259) (pB : p ≠ 137089) (fixed : b = 137089 ∨ b = 274177)
    (thick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (q8 : 8 ∣ n.factorization 67280421310721) (b8 : 8 ∣ n.factorization b) (size : S.card = 3) :
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) ∧
    256 ∣ n.factorization 67280421310721 ∧
    ((b = 274177 → 2048 ∣ n.factorization 274177) ∧
     (b = 137089 → n.factorization 274177 = 1 ∧ 8192 ∣ n.factorization 137089)) := by
  obtain ⟨shape, cap⟩ := triple_shape hp hQ hb size p0 pU pB fixed thick
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have outside (r : ℕ) (out : outsideTriple r) : r ∉ S := by
    rcases out with ⟨lb, neB, neA, neQ⟩
    simp only [shape, Finset.mem_insert, Finset.mem_singleton]
    omega
  have ban (q : ℕ) (bc : Blocked q) : ¬ q ∣ n :=
    blocked_absent h hS hz h2 h5 h19 outside (fun r pr dr lt ↦ by simpa [smallPrimes] using small r pr dr lt) bc
  have divides (r : ℕ) (rs : r ∈ S) : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans ((hS r).mp rs).2.2
  refine ⟨seed_sieve h hS hz h5 ha shape fixed ban, powers_Q h (divides _ hQ) q8 ban, ?_, ?_⟩
  · rintro rfl
    exact powers_A h (divides _ hb) b8 ban
  · rintro rfl
    have ns : 274177 ∉ S := by simp only [shape, Finset.mem_insert, Finset.mem_singleton]; omega
    have once : ¬ 274177^2 ∣ n := fun hd ↦ ns ((hS _).mpr ⟨by norm_num, by decide, hd⟩)
    have seed : 274177 ∣ 2^n.factorization 2+1 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact (by decide : 274177 ∣ 2^64+1).trans (seed_lift (d := 1) ha (by decide) (one_dvd _))
    have aN := component_factor h Nat.prime_two h2 (show Nat.Prime 274177 by norm_num) (by decide) seed
    have pos := (show Nat.Prime 274177 by norm_num).factorization_pos_of_dvd h.2.ne' aN
    have lt : ¬ 2 ≤ n.factorization 274177 := fun he ↦ once (((show Nat.Prime 274177 by norm_num).pow_dvd_iff_le_factorization h.2.ne').mpr he)
    refine ⟨by omega, powers_B h (divides _ hb) b8 ban ?_⟩
    exact disjoint_components h Nat.prime_two (by norm_num) h2 (divides _ hb) (by decide) (by decide) once seed

end Triple

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem geom_tail (J : Finset ℕ) (m : ℕ) (lo : ∀ j ∈ J, m ≤ j) :
    ∑ j ∈ J, (1 / 2 : ℚ)^j ≤ 2 * (1 / 2 : ℚ)^m := by
  let M := J.sup id + 1
  have sub : J ⊆ Finset.Ico m M := fun j hj ↦ Finset.mem_Ico.mpr
    ⟨lo j hj, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  calc
    _ ≤ ∑ j ∈ Finset.Ico m M, (1 / 2 : ℚ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)
    _ ≤ (1 / 2 : ℚ)^m / (1 - 1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

private def oddPart (q : ℕ) := (q+1) / 2^(q+1).factorization 2

private theorem exp_eq {q u : ℕ} (h : oddPart q = u) :
    2^(q+1).factorization 2 * u = q+1 := by
  rw [← h]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

theorem dyadic_fiber (L : Finset ℕ) {u X : ℕ} (u0 : 0 < u) (X0 : 0 < X)
    (shape : ∀ q ∈ L, oddPart q = u ∧ X < q ∧ 2 ∣ q+1) :
    ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 2 / (X : ℚ) ∧
    ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 1 / (u : ℚ) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [div_nonneg, Nat.cast_nonneg]
  let k := fun q : ℕ ↦ (q+1).factorization 2
  let J := L.image k
  have hJ : J.Nonempty := hL.image _
  let m := J.min' hJ
  have hm : m ∈ J := J.min'_mem _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
  have ev : 2^m*u = v+1 := he ▸ exp_eq (shape v hv).1
  have evq : (2 : ℚ)^m*u = (v : ℚ)+1 := by exact_mod_cast ev
  have vX : (X : ℚ) ≤ v+1 := by exact_mod_cast (show X ≤ v+1 by have := (shape v hv).2.1; omega)
  have m1 : 1 ≤ m := he ▸ Nat.prime_two.factorization_pos_of_dvd (by omega) (shape v hv).2.2
  have u2 : 2*u ≤ v+1 := by
    rw [← ev]
    exact Nat.mul_le_mul_right _ (show 2^1 ≤ 2^m from Nat.pow_le_pow_right (by decide) m1)
  have uq : (0 : ℚ) < u := by exact_mod_cast u0
  have Xq : (0 : ℚ) < X := by exact_mod_cast X0
  have u2q : 2*(u : ℚ) ≤ v+1 := by exact_mod_cast u2
  have inj : Set.InjOn k (↑L : Set ℕ) := by
    intro x hx y hy hxy
    have ex := exp_eq (shape x hx).1
    have ey := exp_eq (shape y hy).1
    change (x+1).factorization 2 = (y+1).factorization 2 at hxy
    rw [hxy] at ex
    omega
  have bound : ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 2 / ((v : ℚ)+1) := by
    calc
      _ = ∑ q ∈ L, (1 / 2 : ℚ)^(k q) * (1 / (u : ℚ)) := by
        apply Finset.sum_congr rfl
        intro q hq
        have h : (2 : ℚ)^(k q)*u = (q : ℚ)+1 := by exact_mod_cast exp_eq (shape q hq).1
        rw [one_div_pow, ← h]
        ring
      _ = (∑ j ∈ J, (1 / 2 : ℚ)^j) * (1 / (u : ℚ)) := by
        rw [Finset.sum_mul, Finset.sum_image inj]
      _ ≤ (2 * (1 / 2 : ℚ)^m) * (1 / (u : ℚ)) :=
        mul_le_mul_of_nonneg_right (geom_tail J m (fun j hj ↦ J.min'_le j hj)) (by positivity)
      _ = _ := by rw [one_div_pow, ← evq]; ring
  exact ⟨bound.trans (div_le_div_of_nonneg_left (by norm_num) Xq vX),
    bound.trans ((div_le_div_iff₀ (by positivity) uq).mpr (by linarith))⟩

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def Supported (S : Finset ℕ) (u : ℕ) : Prop :=
  u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S

theorem smooth_tail (L S D : Finset ℕ) {X : ℕ} (hX : 2 ≤ X)
    (hs : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, Supported S u)
    (hL : ∀ q ∈ L, X < q ∧ 2 ∣ q+1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) :
    ∑ q ∈ L, 2 / ((q : ℚ)-1) ≤
      4 * ((D.card : ℚ)*(2 / X) +
        (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ))) := by
  classical
  let U := L.image oddPart ∪ D
  have dsub : D ⊆ U := Finset.subset_union_right
  have maps (q) (hq : q ∈ L) : oddPart q ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
  have supp (u) (hu : u ∈ U) : Supported S u := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      have neq : q+1 ≠ 0 := by omega
      refine ⟨(Nat.ordCompl_pos 2 neq).ne', fun r hr hd ↦ ?_⟩
      exact (hL q hq).2.2 r hr (fun eq ↦ by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two neq hd)
        (hd.trans (Nat.ordCompl_dvd _ _))
    · exact hD u hu
  let F := fun u : ℕ ↦ ∑ q ∈ L.filter (fun q ↦ oddPart q = u), 1/((q : ℚ)+1)
  have fiber (u) (hu : u ∈ U) : F u ≤ 2/(X : ℚ) ∧ F u ≤ 1/(u : ℚ) :=
    dyadic_fiber _ (Nat.pos_of_ne_zero (supp u hu).1) (by omega) (fun q hq ↦ by
      obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
      exact ⟨he,(hL _ hqL).1,(hL _ hqL).2.1⟩)
  have small : ∑ u ∈ D, F u ≤ (D.card : ℚ)*(2 / X) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul D F (2/(X : ℚ))
      (fun u hu ↦ (fiber u (dsub hu)).1)
  have large : ∑ u ∈ U \ D, F u ≤
      ∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ) := by
    refine (Finset.sum_le_sum (fun u hu ↦ (fiber u (Finset.sdiff_subset hu)).2)).trans ?_
    rw [Finset.sum_sdiff_eq_sub dsub]
    exact sub_le_sub_right (smooth_recip S hs U supp) _
  have total : ∑ q ∈ L, 1/((q : ℚ)+1) ≤ (D.card : ℚ)*(2/X) +
      (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    change ∑ u ∈ U, F u ≤ _
    rw [← Finset.sum_sdiff (f := F) dsub]
    linarith
  calc
    _ ≤ ∑ q ∈ L, 4 * (1 / ((q : ℚ)+1)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by have := (hL _ hq).1; omega)
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ = 4 * ∑ q ∈ L, 1 / ((q : ℚ)+1) := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def tailMass (S D : Finset ℕ) (N X : ℕ) : ℚ :=
  (N : ℚ)*(2/X) + 4*((D.card : ℚ)*(2/X) +
    (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)))

theorem high_product {P S D C : Finset ℕ} {a K K' X : ℕ}
    (hX : 2 ≤ X) (hS : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, Supported S u)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (balance : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (low : ∀ q ∈ P, q ≤ X → q ∈ C)
    (mass : tailMass S D C.card X < 1) :
    ∏ q ∈ P.filter (fun q ↦ X < q), (1+1/(q : ℚ)) ≤
      1/(1-tailMass S D C.card X) := by
  classical
  obtain ⟨closed,_,unique,_⟩ := facts hP hK balance
  obtain ⟨g,hg⟩ := exists_child S
  let H := P.filter (fun q ↦ X < q)
  let R := H.filter (fun q ↦ g q ∉ H)
  have memP {q} (hq : q ∈ H) : q ∈ P := (Finset.mem_filter.mp hq).1
  have isprime {q} (hq : q ∈ H) := hP q (memP hq)
  have nonone {q} (hq : g q ∈ H) : g q ≠ 1 := (isprime hq).1.ne_one
  have edge {q} (hq : q ∈ H) (h : g q ≠ 1) : g q ∈ P := by
    obtain ⟨hr,h2,hs⟩ := (hg q).2.2.1 h
    exact closed _ hr h2 hs _ (memP hq) (hg q).1
  have inj {q q'} (hq : q ∈ H) (hq' : q' ∈ H) (h : g q ≠ 1) (he : g q = g q') :
      q = q' := by
    obtain ⟨hr,h2,hs⟩ := (hg q).2.2.1 h
    exact unique _ hr h2 hs q (memP hq) q' (memP hq') (hg q).1 (he ▸ (hg q').1)
  have twice {q} (hq : q ∈ H) (hc : g q ∈ H) : 2*g q ≤ q+1 :=
    two_mul_le (isprime hc).1 (isprime hc).2 (isprime hq).1 (isprime hq).2 (hg q).1
  let β := fun q : ℕ ↦ ((q : ℚ)+1)/((q : ℚ)-1)
  have path : ∏ q ∈ H, (1+1/(q : ℚ)) ≤ ∏ q ∈ R, β q :=
    path_bound g β H.card H rfl (fun _ h ↦ (isprime h).1.pos)
      (fun q h hc ↦ by have := twice h hc; have := (isprime hc).1.two_le; omega)
      (fun _ h _ h' hc he ↦ inj h h' (nonone hc) he)
      (fun _ h ↦ one_add_le_B (isprime h).1.two_le)
      (fun _ h hc ↦ B_step (isprime hc).1.two_le (twice h hc))
  let w := fun q : ℕ ↦ 2/((q : ℚ)-1)
  let T := R.filter (fun q ↦ g q ≠ 1)
  let L := R.filter (fun q ↦ ¬g q ≠ 1)
  have rH {q} (h : q ∈ R) : q ∈ H := (Finset.mem_filter.mp h).1
  have size : T.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q h
      obtain ⟨hr,hn⟩ := Finset.mem_filter.mp h
      have hp := edge (rH hr) hn
      have out : g q ∉ H := (Finset.mem_filter.mp hr).2
      exact low _ hp (by by_contra! hlt; exact out (Finset.mem_filter.mpr ⟨hp,hlt⟩))
    · intro q h q' h' he
      exact inj (rH (Finset.mem_filter.mp h).1) (rH (Finset.mem_filter.mp h').1)
        (Finset.mem_filter.mp h).2 he
  have large {q} (hq : q ∈ R) : X < q := (Finset.mem_filter.mp (rH hq)).2
  have Xpos : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
  have ws : ∑ q ∈ T, w q ≤ (C.card : ℚ)*(2/X) := by
    calc
      _ ≤ T.card • (2/(X : ℚ)) := Finset.sum_le_card_nsmul _ _ _ (fun q hq ↦ by
        have hn : X+1 ≤ q := large (Finset.mem_filter.mp hq).1
        have hh : (X : ℚ)+1 ≤ q := by exact_mod_cast hn
        exact div_le_div_of_nonneg_left (by norm_num) Xpos (by linarith))
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have wl := smooth_tail L S D hX hS hD (fun q hq ↦ by
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hq
    have odd := (isprime (rH hr)).1.eq_two_or_odd.resolve_left (isprime (rH hr)).2
    exact ⟨large hr, by omega, (hg q).2.1 (not_not.mp he)⟩)
  have sumBound : ∑ q ∈ R, w q ≤ tailMass S D C.card X := by
    have he := Finset.sum_filter_add_sum_filter_not R (fun q ↦ g q ≠ 1) w
    change ∑ q ∈ T, w q + ∑ q ∈ L, w q = _ at he
    unfold tailMass
    change ∑ q ∈ L, w q ≤ _ at wl
    linarith
  have pos {q} (hq : q ∈ R) : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by have := large hq; omega)
  have wn (q) (hq : q ∈ R) : 0 ≤ w q := div_nonneg (by norm_num) (by linarith [pos hq])
  have eq : ∏ q ∈ R, β q = ∏ q ∈ R, (1+w q) := by
    apply Finset.prod_congr rfl
    intro q hq
    dsimp [β,w]
    field_simp [ne_of_gt (sub_pos.mpr (pos hq))]
    ring
  have prod0 : 0 ≤ ∏ q ∈ R, (1+w q) :=
    Finset.prod_nonneg fun q hq ↦ by linarith [wn q hq]
  refine path.trans ?_
  rw [eq,le_div_iff₀ (by linarith : 0 < 1-tailMass S D C.card X)]
  have hs := one_sub_sum_mul_prod_le R w wn
  nlinarith [mul_nonneg (sub_nonneg.mpr sumBound) prod0]

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def simple (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun r ↦ r ∉ S)
private def low (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ r ≤ X)
private def high (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ X < r)
private def budget (n : ℕ) (S : Finset ℕ) (X : ℕ) :=
  padicValNat 2 n + 1 - S.card - ∑ q ∈ low n S X, (q+1).factorization 2

theorem mem_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) :
    q ∈ simple n S ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S := by
  simp only [simple, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  tauto

theorem two_budget {n X : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) :
    S.card + ∑ q ∈ low n S X, (q+1).factorization 2 + (high n S X).card ≤ padicValNat 2 n+1 := by
  classical
  let w := fun q : ℕ ↦ (1+q^n.factorization q).factorization 2
  let O := n.primeFactors.erase 2
  have oddweight {q : ℕ} (hq : q ∈ O) : 1 ≤ w q := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have odd := (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two ne
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    rw [add_comm, ← even_iff_two_dvd]
    exact (odd.pow).add_one
  have one {q} (hq : q ∈ simple n S) : w q = (q+1).factorization 2 := by
    obtain ⟨pr,ne,dv,ns⟩ := (mem_simple h.2.ne').mp hq
    have pos := pr.factorization_pos_of_dvd h.2.ne' dv
    have lt : ¬ 2 ≤ n.factorization q := fun he ↦
      ns ((hs q).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩)
    dsimp [w]
    rw [show n.factorization q = 1 by omega, pow_one, add_comm]
  have sumAll : ∑ q ∈ O, w q ≤ padicValNat 2 n+1 := by
    have he := congrArg (fun t : ℕ ↦ t.factorization 2) (prod_eq_two_mul h)
    change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 2 = (2*n).factorization 2 at he
    rw [Nat.factorization_prod (fun _ _ ↦ by positivity), Nat.factorization_mul (by decide) h.2.ne'] at he
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_def n Nat.prime_two] at he
    refine (Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)).trans ?_
    change (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization 2) ≤ _
    omega
  have rep : O.filter (fun q ↦ q ∈ S) = S := by
    ext q
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hq
    obtain ⟨pr,ne,dv⟩ := (hs q).mp hq
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
      ⟨pr,(dvd_pow_self q (by decide : 2 ≠ 0)).trans dv,h.2.ne'⟩⟩
  have sw : S.card ≤ ∑ q ∈ S, w q := by
    calc
      _ = ∑ _q ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq ↦ oddweight ((by
        rw [← rep] at hq
        exact (Finset.mem_filter.mp hq).1) : q ∈ O)
  have lh : ∑ q ∈ low n S X, (q+1).factorization 2 = ∑ q ∈ low n S X, w q :=
    Finset.sum_congr rfl fun q hq ↦ (one (Finset.mem_filter.mp hq).1).symm
  have hw : (high n S X).card ≤ ∑ q ∈ high n S X, w q := by
    calc
      _ = ∑ _q ∈ high n S X, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq ↦ oddweight (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have split := Finset.sum_filter_add_sum_filter_not O (fun q ↦ q ∈ S) w
  rw [rep] at split
  change ∑ q ∈ S, w q + ∑ q ∈ simple n S, w q = _ at split
  have parts := Finset.sum_filter_add_sum_filter_not (simple n S) (fun q ↦ q ≤ X) w
  simp only [not_le] at parts
  change ∑ q ∈ low n S X, w q + ∑ q ∈ high n S X, w q = _ at parts
  omega

theorem cardinal_tail {n X : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (hX : 0 < X)
    (room : budget n S X < X) :
    ∏ q ∈ high n S X, (1+1/(q : ℚ)) ≤ 1/(1-(budget n S X : ℚ)/X) := by
  have Xq : (0 : ℚ) < X := by exact_mod_cast hX
  have cap : (high n S X).card ≤ budget n S X := by
    have := two_budget (X := X) h hs
    unfold budget
    omega
  have bound : (∑ q ∈ high n S X, 1/(q : ℚ)) ≤ (budget n S X : ℚ)/X := by
    calc
      _ ≤ (high n S X).card • (1/(X : ℚ)) := Finset.sum_le_card_nsmul _ _ _
        (fun q hq ↦ one_div_le_one_div_of_le Xq (by exact_mod_cast (Finset.mem_filter.mp hq).2.le))
      _ ≤ _ := by
        rw [nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast cap) Xq.le
  have pos : 0 < 1-(budget n S X : ℚ)/X := by
    have : (budget n S X : ℚ)/X < 1 := (div_lt_one Xq).mpr (by exact_mod_cast room)
    linarith
  rw [le_div_iff₀ pos]
  have e := one_sub_sum_mul_prod_le (high n S X) (fun q : ℕ ↦ 1/(q : ℚ)) (fun _ _ ↦ by positivity)
  have nonneg : 0 ≤ ∏ q ∈ high n S X, (1+1/(q : ℚ)) := Finset.prod_nonneg fun _ _ ↦ by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr bound) nonneg]

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def abundance (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q : ℚ))
private def boost (n : ℕ) (S : Finset ℕ) : ℚ :=
  (1+1/(2 : ℚ)^(padicValNat 2 n)) * ∏ r ∈ S, (1+1/(r : ℚ)^2)

/-- The actual low simple factors must attain the stated lower abundance thresholds. -/
private def Window (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    abundance (low n S X) ≤ 2 ∧
    (S.card + (∑ q ∈ low n S X, (q+1).factorization 2) + (high n S X).card ≤ padicValNat 2 n+1) ∧
    (∀ C D : Finset ℕ, low n S X ⊆ C → (∀ u ∈ D, Supported S u) →
      tailMass S D C.card X < 1 →
      2*(1-tailMass S D C.card X) ≤ boost n S * abundance (low n S X)) ∧
    (budget n S X < X →
      2*(1-(budget n S X : ℚ)/X) ≤ boost n S * abundance (low n S X))

theorem window_of_perfect {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (h2 : 2 ∣ n) : Window n S := by
  classical
  obtain ⟨K,K',P,hP,hK,KK,ratio,E,mem⟩ := setup7 h hs h2
  have link : P = simple n S := Finset.ext fun q ↦ (mem q).trans (mem_simple h.2.ne').symm
  subst P
  have K0 : K ≠ 0 := fun e ↦ ((hs 2).mp (hK 2 Nat.prime_two (e ▸ dvd_zero 2))).2.1 rfl
  have Kq : (0 : ℚ) < K := by exact_mod_cast Nat.pos_of_ne_zero K0
  let a := padicValNat 2 n
  let P := simple n S
  have hpos (q) (hq : q ∈ P) : 0 < q := (hP q hq).1.pos
  have hEq : (1+1/(2 : ℚ)^a) * ((K' : ℚ) / K) * abundance P = 2 := by
    have hY : (0 : ℚ) < ∏ q ∈ P, (q : ℚ) :=
      Finset.prod_pos fun q hq ↦ by exact_mod_cast hpos q hq
    have hcast : ((2 : ℚ)^a+1)*K'*∏ q ∈ P, ((q : ℚ)+1) =
        2^(a+1)*K*∏ q ∈ P,(q : ℚ) := by
      have e := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at e
      exact e
    have e : abundance P = (∏ q ∈ P, ((q : ℚ)+1)) / ∏ q ∈ P, (q : ℚ) := by
      rw [abundance,← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
      field_simp
    have powpos : (0 : ℚ) < (2 : ℚ)^a := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  intro X X2
  have split : abundance (low n S X) * abundance (high n S X) = abundance P := by
    simpa only [abundance,low,high,not_le] using
      Finset.prod_filter_mul_prod_filter_not P (fun q ↦ q ≤ X) (fun q : ℕ ↦ 1+1/(q : ℚ))
  have base1 : (1 : ℚ) ≤ 1+1/(2 : ℚ)^a := by
    have : (0 : ℚ) ≤ 1/(2 : ℚ)^a := by positivity
    linarith
  have ratio1 : (1 : ℚ) ≤ (K' : ℚ)/K := (one_le_div Kq).mpr (by exact_mod_cast KK)
  have fac1 : (1 : ℚ) ≤ (1+1/(2 : ℚ)^a)*((K' : ℚ)/K) := one_le_mul_of_one_le_of_one_le base1 ratio1
  have abund1 (T : Finset ℕ) : 1 ≤ abundance T := one_le_prod_one_add T _ (fun _ _ ↦ by positivity)
  have bnd : (1+1/(2 : ℚ)^a)*((K' : ℚ)/K) ≤ boost n S := mul_le_mul_of_nonneg_left ratio (by positivity)
  have value : (1+1/(2 : ℚ)^a)*((K' : ℚ)/K)*abundance (low n S X)*abundance (high n S X) = 2 := by
    rw [mul_assoc,split,hEq]
  have lim (d : ℚ) (hd : d < 1) (hh : abundance (high n S X) ≤ 1/(1-d)) :
      2*(1-d) ≤ boost n S * abundance (low n S X) := by
    have l := mul_le_mul_of_nonneg_right bnd (by linarith [abund1 (low n S X)] : 0 ≤ abundance (low n S X))
    have v := mul_le_mul l hh (by linarith [abund1 (high n S X)]) (by nlinarith [abund1 (low n S X)])
    rw [value, mul_one_div] at v
    exact (le_div_iff₀ (by linarith)).mp v
  refine ⟨?_,two_budget h hs,?_,?_⟩
  · calc
      abundance (low n S X) ≤ abundance (low n S X) * ((1+1/(2 : ℚ)^a)*((K' : ℚ)/K)) :=
        le_mul_of_one_le_right (by linarith [abund1 (low n S X)]) fac1
      _ = (1+1/(2 : ℚ)^a)*((K' : ℚ)/K)*abundance (low n S X) := mul_comm _ _
      _ ≤ _ := (le_mul_of_one_le_right (by exact mul_nonneg (by linarith : 0 ≤ (1+1/(2 : ℚ)^a)*((K' : ℚ)/K)) (by linarith [abund1 (low n S X)])) (abund1 (high n S X))).trans_eq value
  · intro C D cover smooth hm
    exact lim _ hm (high_product X2 (fun r hr ↦ ((hs r).mp hr).1) smooth hP hK E
      (fun q hq small ↦ cover (Finset.mem_filter.mpr ⟨hq,small⟩)) hm)
  · intro room
    have Xpos : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
    exact lim _ ((div_lt_one Xpos).mpr (by exact_mod_cast room)) (cardinal_tail h hs (by omega) room)

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All bounded products of the indicated prime powers. The first coordinate
is the prime and the second coordinate is its largest allowed exponent. -/
private def products (V : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (r,e) :: rest =>
    let smaller := products V rest
    (List.range (e+1)).flatMap fun k ↦
      (smaller.map (fun u ↦ r^k*u)).filter (fun t ↦ t ≤ V)

/-- Every positive bounded integer supported by the listed primes appears.
Repeating a base in the list only enlarges the set of generated products. -/
theorem products_complete (V : ℕ) (G : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (small : t ≤ V)
    (allowed : ∀ f : ℕ, f.Prime → f ∣ t → ∃ e, (f,e) ∈ G ∧ t.factorization f ≤ e) :
    t ∈ products V G := by
  induction G generalizing t with
  | nil =>
    by_cases he : t = 1
    · simp [he,products]
    · obtain ⟨_,im,_⟩ := allowed t.minFac (Nat.minFac_prime he) (Nat.minFac_dvd _)
      simp at im
  | cons head rest ih =>
    obtain ⟨r,e⟩ := head
    by_cases useHead : r.Prime ∧ r ∣ t ∧ t.factorization r ≤ e
    · obtain ⟨pr,dv,le⟩ := useHead
      let u := t / r^t.factorization r
      have up : 0 < u := Nat.ordCompl_pos r ht.ne'
      have du : u ∣ t := Nat.ordCompl_dvd _ _
      have recombine : r^t.factorization r * u = t := Nat.ordProj_mul_ordCompl_eq_self _ _
      have inside : u ∈ products V rest := by
        apply ih up ((Nat.le_of_dvd ht du).trans small)
        intro f pf fd
        have ne : f ≠ r := fun h ↦ by subst f; exact Nat.not_dvd_ordCompl pr ht.ne' fd
        obtain ⟨a,mem,cap⟩ := allowed f pf (fd.trans du)
        refine ⟨a,?_,(Nat.factorization_le_iff_dvd up.ne' ht.ne').mpr du f |>.trans cap⟩
        rcases List.mem_cons.mp mem with h | h
        · exact (ne (congrArg Prod.fst h)).elim
        · exact h
      apply List.mem_flatMap.mpr
      refine ⟨t.factorization r,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
      exact List.mem_map.mpr ⟨u,inside,recombine⟩
    · have inside : t ∈ products V rest := by
        apply ih ht small
        intro f pf fd
        obtain ⟨a,mem,cap⟩ := allowed f pf fd
        rcases List.mem_cons.mp mem with he | he
        · cases he
          exact (useHead ⟨pf,fd,cap⟩).elim
        · exact ⟨a,he,cap⟩
      apply List.mem_flatMap.mpr
      refine ⟨0,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
      exact List.mem_map.mpr ⟨t,inside,by simp⟩

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def generators (s spent c : List ℕ) (h : ℕ) : List (ℕ × ℕ) :=
  ((2 :: s).map (fun r ↦ (r,h))) ++ ((c.filter (fun r ↦ r ∉ spent)).map (fun r ↦ (r,1)))

theorem closed_cover {P : Finset ℕ} {s spent c : List ℕ} {a K K' X h : ℕ}
    (height : X+1 < 2^(h+1))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ r : ℕ, r.Prime → r ∣ K → r ∈ s.toFinset)
    (E : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (spentParent : ∀ r ∈ spent, ∃ m ∈ P, m ∈ c ∧ r ∣ m+1)
    (eligible : ℕ → Prop) (necessary : ∀ q ∈ P, q ≤ X → q ∉ c → eligible q)
    (closed : ∀ t ∈ products (X+1) (generators s spent c h),
      (t-1).Prime → eligible (t-1) → t-1 ∈ c) :
    ∀ q ∈ P, q ≤ X → q ∈ c := by
  obtain ⟨cl,_,uni,_,_,sq,_⟩ := facts hP hK E
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq small
    by_contra nc
    have pos : 0 < q+1 := by omega
    have member : q+1 ∈ products (X+1) (generators s spent c h) := by
      apply products_complete _ _ pos (by omega)
      intro r pr dv
      by_cases big : r = 2 ∨ r ∈ s
      · refine ⟨h,List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_cons.mpr big,rfl⟩),?_⟩
        by_contra! tooLarge
        have power : 2^(h+1) ≤ r^(q+1).factorization r := by
          calc
            2^(h+1) ≤ r^(h+1) := Nat.pow_le_pow_left pr.two_le _
            _ ≤ _ := Nat.pow_le_pow_right pr.pos tooLarge
        have le := Nat.le_of_dvd pos (Nat.ordProj_dvd (q+1) r)
        omega
      · push Not at big
        have ns : r ∉ s.toFinset := by simpa using big.2
        have rp := cl r pr big.1 ns q hq dv
        have twice := two_mul_le pr big.1 (hP q hq).1 (hP q hq).2 dv
        have rc := ih r (by have := pr.two_le; omega) rp (by have := pr.two_le; omega)
        have free : r ∉ spent := by
          intro used
          obtain ⟨m,hm,hmc,edge⟩ := spentParent r used
          exact nc (uni r pr big.1 ns q hq m hm dv edge ▸ hmc)
        refine ⟨1,List.mem_append_right _ (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨rc,by simpa using free⟩,rfl⟩),?_⟩
        by_contra! large
        exact sq r pr big.1 ns q hq (by simpa only [pow_two] using
          (pr.pow_dvd_iff_le_factorization pos.ne').mpr (show 2 ≤ (q+1).factorization r from large))
    have answer := closed (q+1) member (by simpa using (hP q hq).1) (by simpa using necessary q hq small nc)
    exact nc (by simpa using answer)

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def core : List ℕ := [3,5,7,19,31,223,991,1783]
private def spent : List ℕ := [3,5,7,31,223]
private def support (p b : ℕ) := [p,b,67280421310721]
private def special (p b : ℕ) : Finset ℕ := {1,p,b}

private def wheel : ℕ := 47627803207274453619963653825415154198868504558788460306577031095690996304833866367853846554459837743042494582533182406897119126001431157676093742699129145211825537313906204004496951856874480902011541778167678448172335706365891574629246095092690412384818482374147632159071698831569502331749042841444805614514123485534720656630761789931262880928748635612684026600101676149174250561675478326645695928409486293774932426506138252092846319788855403795522097478498584726963004980878593001434507958074120208490719784192904561100600871187255774657425702183486710721464891585160294197787846590956039933993827485455477808046724102962858996216259571434141551832717031614623477118189968288374019119906300018606924708900172580225074366991513258360488732182849722778777906376311846616276205088366955473657367965910

set_option maxRecDepth 8192 in
private theorem wheel_factorial : wheel ∣ Nat.factorial 1898 := by decide

theorem wheel_prime {q : ℕ} (qprime : q.Prime) (qlo : 1899 ≤ q) : Nat.gcd q wheel = 1 := by
  change q.Coprime wheel
  apply qprime.coprime_iff_not_dvd.mpr
  intro dv
  have := (Nat.Prime.dvd_factorial qprime).mp (dv.trans wheel_factorial)
  omega

private def eligible (p b : ℕ) (once : Bool) (q : ℕ) : Bool :=
  1899 ≤ q && q % 3 == 1 && !(support p b).contains q &&
    (once || q != 7927) && q.gcd wheel == 1

private structure Trial where
  cutoff : ℕ
  height : ℕ
  pool : List ℕ

private def covers (p b : ℕ) (once : Bool) (t : Trial) : Bool :=
  (products (t.cutoff+1) (generators (support p b) spent t.pool t.height)).all
    (fun k ↦ !(eligible p b once (k-1)) || t.pool.contains (k-1))

private structure Conditions (n p b : ℕ) (once : Bool) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  evenN : 2 ∣ n
  large : 64 ≤ padicValNat 2 n
  repeats : ∀ r, r ∈ (support p b).toFinset ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n
  coreIn : ∀ r ∈ core, r ∈ simple n (support p b).toFinset
  small : ∀ r ∈ simple n (support p b).toFinset, r < 1899 → r ∈ core
  modThree : ∀ r ∈ simple n (support p b).toFinset, 1899 ≤ r → r % 3 = 1
  flag : 7927 ∈ simple n (support p b).toFinset → once = true

theorem listed {n p b : ℕ} {once : Bool} (actual : Conditions n p b once) (t : Trial)
    (ht : t.cutoff+1 < 2^(t.height+1))
    (base : ∀ r ∈ core, r ∈ t.pool) (test : covers p b once t = true) :
    low n (support p b).toFinset t.cutoff ⊆ t.pool.toFinset := by
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 actual.perfect actual.repeats actual.evenN
  have link : P = simple n (support p b).toFinset := Finset.ext fun q ↦ (pm q).trans (mem_simple actual.perfect.2.ne').symm
  subst P
  have parents (r) (hr : r ∈ spent) : ∃ m ∈ simple n (support p b).toFinset, m ∈ t.pool ∧ r ∣ m+1 := by
    have get (m) (hm : m ∈ core) (dvd : r ∣ m+1) : ∃ j ∈ simple n (support p b).toFinset, j ∈ t.pool ∧ r ∣ j+1 :=
      Exists.intro m (And.intro (actual.coreIn m hm) (And.intro (base m hm) dvd))
    simp only [spent,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact get 5 (by decide) (by decide)
    · exact get 19 (by decide) (by decide)
    · exact get 223 (by decide) (by decide)
    · exact get 991 (by decide) (by decide)
    · exact get 1783 (by decide) (by decide)
  have necessary (q) (hq : q ∈ simple n (support p b).toFinset) (_ : q ≤ t.cutoff) (nc : q ∉ t.pool) :
      eligible p b once q = true := by
    have lo : 1899 ≤ q := by by_contra! v; exact nc (base q (actual.small q hq v))
    have neq := ((mem_simple actual.perfect.2.ne').mp hq).2.2.2
    have ns : q ∉ support p b := by simpa using neq
    have flag : once = true ∨ q ≠ 7927 := by by_cases eq : q = 7927; exact Or.inl (actual.flag (eq ▸ hq)); exact Or.inr eq
    simpa [eligible,lo,actual.modThree q hq lo,ns,wheel_prime (hP q hq).1 lo] using flag
  have closed (k) (hk : k ∈ products (t.cutoff+1) (generators (support p b) spent t.pool t.height))
      (_ : (k-1).Prime) (ok : eligible p b once (k-1) = true) : k-1 ∈ t.pool := by
    unfold covers at test
    have := List.all_eq_true.mp test k hk
    simpa [ok] using this
  intro r hr
  obtain ⟨rp,rX⟩ := Finset.mem_filter.mp hr
  exact List.mem_toFinset.mpr (closed_cover ht hP hK E parents (fun q ↦ eligible p b once q = true)
    necessary closed r rp rX)

end Erdos1052Cutoff

namespace Erdos1052Cutoff

private def upperBoost (p b : ℕ) : ℚ :=
  (1+1/(2 : ℚ)^64) * ∏ r ∈ (support p b).toFinset, (1+1/(r : ℚ)^2)

private def separated (p b : ℕ) (t : Trial) : Prop :=
  let d := tailMass (support p b).toFinset (special p b) t.pool.toFinset.card t.cutoff
  d < 1 ∧ upperBoost p b * abundance t.pool.toFinset < 2*(1-d)

private instance (p b : ℕ) (t : Trial) : Decidable (separated p b t) := by
  unfold separated
  infer_instance

private def validTrial (p b : ℕ) (o : Bool) (t : Trial) : Bool :=
  2 ≤ t.cutoff && t.cutoff+1 < 2^(t.height+1) &&
  core.all (fun q ↦ t.pool.contains q) && covers p b o t && decide (separated p b t)

theorem exclude_trial {n p b : ℕ} {once : Bool} (actual : Conditions n p b once) (t : Trial)
    (cert : validTrial p b once t = true) : False := by
  simp only [validTrial,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨X2,ht⟩,base⟩,test⟩,hm,sep⟩ := cert
  have cover := listed actual t ht (fun r hr ↦ by simpa using List.all_eq_true.mp base r hr) test
  let S := (support p b).toFinset
  have supported (r) (hr : r ∈ S) : Supported S r := by
    have prime := ((actual.repeats r).mp hr).1
    exact ⟨prime.ne_zero,fun d hd dv ↦ (Nat.prime_dvd_prime_iff_eq hd prime).mp dv ▸ hr⟩
  have dOk : ∀ d ∈ special p b, Supported S d := by
    intro d member
    simp only [special,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨by decide,fun r hr dv ↦ absurd (Nat.dvd_one.mp dv) hr.ne_one⟩
    · exact supported _ (by simp [S,support])
    · exact supported _ (by simp [S,support])
  have w := window_of_perfect actual.perfect actual.repeats actual.evenN t.cutoff X2
  have bound := w.2.2.1 t.pool.toFinset (special p b) cover dOk hm
  have cap : boost n S ≤ upperBoost p b := by
    have le : (2 : ℚ)^64 ≤ (2 : ℚ)^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) actual.large
    have f : (1+1/(2 : ℚ)^(padicValNat 2 n)) ≤ 1+1/(2 : ℚ)^64 := by linarith [one_div_le_one_div_of_le (by positivity) le]
    apply mul_le_mul_of_nonneg_right f
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  have full : abundance (low n S t.cutoff) ≤ abundance t.pool.toFinset := by
    apply Finset.prod_le_prod_of_subset_of_one_le cover
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper0 : 0 ≤ upperBoost p b := by
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  have low0 : 0 ≤ abundance (low n S t.cutoff) := Finset.prod_nonneg fun _ _ ↦ by positivity
  exact (not_lt_of_ge (bound.trans (mul_le_mul cap full low0 upper0))) sep

end Erdos1052Cutoff

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem coreFacts {q : ℕ} (hq : q ∈ core) : q.Prime ∧ q ≠ 2 ∧ q < 1899 := by
  simp only [core,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem outsideSmall {q p b : ℕ} (lt : q < 1899) (lo : 3151 ≤ p) (hb : b = 137089 ∨ b = 274177) :
    q ∉ ({p,b,67280421310721} : Finset ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem threeRemainder {q : ℕ} (h1 : ¬ 3 ∣ q+1) (h0 : ¬ 3 ∣ q) : q % 3 = 1 := by omega

theorem actual_conditions {n p b : ℕ} {S : Finset ℕ} {flag : Bool} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (shape : S = {p,b,67280421310721})
    (lo : 3151 ≤ p) (fixed : b = 137089 ∨ b = 274177)
    (a64 : 64 ≤ padicValNat 2 n)
    (small : ∀ q, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q ∈ core)
    (anchor : ∀ q ∈ core, q ∣ n)
    (once : (7927 ∣ n ∧ ¬7927^2 ∣ n) → flag = true) :
    Conditions n p b flag := by
  have equal : S = (support p b).toFinset := by simpa [support] using shape
  have two : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have lowMem (q) (hq : q ∈ core) : q ∈ simple n S := by
    obtain ⟨pr,ne,lt⟩ := coreFacts hq
    exact (mem_simple h.2.ne').mpr ⟨pr,ne,anchor q hq,shape ▸ outsideSmall lt lo fixed⟩
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h hs two
  have pp : P = simple n S := Finset.ext fun q ↦ (pm q).trans (mem_simple h.2.ne').symm
  subst P
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  have threeP := lowMem 3 (by decide)
  have fiveP := lowMem 5 (by decide)
  have ns := ((mem_simple h.2.ne').mp threeP).2.2.2
  constructor
  · exact h
  · exact two
  · exact a64
  · simpa only [← equal] using hs
  · simpa only [← equal] using lowMem
  · rw [← equal]
    intro q hq qlo
    obtain ⟨pr,ne,dv,_⟩ := (mem_simple h.2.ne').mp hq
    exact (small q pr dv qlo).resolve_left ne
  · rw [← equal]
    intro q hq qlo
    have no3 : ¬3 ∣ q+1 := by
      intro dvd
      have e := unique 3 (by decide) (by decide) ns q hq 5 fiveP dvd (by decide)
      omega
    have no3q : ¬3 ∣ q := by
      intro dvd
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP q hq).1).mp dvd
      omega
    exact threeRemainder no3 no3q
  · rw [← equal]
    intro hq
    obtain ⟨prime,ne,dv,out⟩ := (mem_simple h.2.ne').mp hq
    exact once ⟨dv,fun sq ↦ out ((hs _).mpr ⟨prime,ne,sq⟩)⟩

end Erdos1052Cutoff

namespace Erdos1052Cutoff
private def no7927Candidates : List ℕ := [3319, 3331, 3391, 3499, 3529, 3607, 3697, 3709, 3739, 3769, 3877, 3967, 4027, 4051, 4111, 4159, 4177, 4231, 4261, 4339, 4357, 4447, 4507, 4567, 4591, 4621, 4639, 4801, 4831, 4861, 4909, 4951, 4987, 5167, 5179, 5227, 5419, 5431, 5479, 5557, 5581, 5659, 5749, 5839, 5851, 6037, 6079]

private def pairListed (p : ℕ) : Bool :=
  p % 3 != 1 || p.gcd wheel != 1 || (2*p-1).gcd wheel != 1 || no7927Candidates.contains p

set_option maxRecDepth 4096 in
private theorem pass3188 : ((List.range' 3188 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass3316 : ((List.range' 3316 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass3444 : ((List.range' 3444 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass3572 : ((List.range' 3572 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass3700 : ((List.range' 3700 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass3828 : ((List.range' 3828 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass3956 : ((List.range' 3956 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4084 : ((List.range' 4084 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4212 : ((List.range' 4212 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4340 : ((List.range' 4340 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4468 : ((List.range' 4468 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4596 : ((List.range' 4596 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4724 : ((List.range' 4724 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4852 : ((List.range' 4852 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass4980 : ((List.range' 4980 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5108 : ((List.range' 5108 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5236 : ((List.range' 5236 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5364 : ((List.range' 5364 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5492 : ((List.range' 5492 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5620 : ((List.range' 5620 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5748 : ((List.range' 5748 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass5876 : ((List.range' 5876 128).all pairListed) = true := by decide
set_option maxRecDepth 4096 in
private theorem pass6004 : ((List.range' 6004 108).all pairListed) = true := by decide

theorem no7927_list {p : ℕ} (pLo : 3188 ≤ p) (pHi : p ≤ 6111)
    (mod3 : p % 3 = 1) (pr : p.Prime) (qr : (2*p-1).Prime) : p ∈ no7927Candidates := by
  have test {i k : ℕ} (h : (List.range' i k).all pairListed = true) (lo : i ≤ p) (hi : p < i+k) :
      pairListed p = true := by
    apply List.all_eq_true.mp h
    exact List.mem_range'_1.mpr ⟨lo,hi⟩
  have good : pairListed p = true := by
    by_cases bound3188 : p < 3316
    · exact test pass3188 (by omega) (by omega)
    by_cases bound3316 : p < 3444
    · exact test pass3316 (by omega) (by omega)
    by_cases bound3444 : p < 3572
    · exact test pass3444 (by omega) (by omega)
    by_cases bound3572 : p < 3700
    · exact test pass3572 (by omega) (by omega)
    by_cases bound3700 : p < 3828
    · exact test pass3700 (by omega) (by omega)
    by_cases bound3828 : p < 3956
    · exact test pass3828 (by omega) (by omega)
    by_cases bound3956 : p < 4084
    · exact test pass3956 (by omega) (by omega)
    by_cases bound4084 : p < 4212
    · exact test pass4084 (by omega) (by omega)
    by_cases bound4212 : p < 4340
    · exact test pass4212 (by omega) (by omega)
    by_cases bound4340 : p < 4468
    · exact test pass4340 (by omega) (by omega)
    by_cases bound4468 : p < 4596
    · exact test pass4468 (by omega) (by omega)
    by_cases bound4596 : p < 4724
    · exact test pass4596 (by omega) (by omega)
    by_cases bound4724 : p < 4852
    · exact test pass4724 (by omega) (by omega)
    by_cases bound4852 : p < 4980
    · exact test pass4852 (by omega) (by omega)
    by_cases bound4980 : p < 5108
    · exact test pass4980 (by omega) (by omega)
    by_cases bound5108 : p < 5236
    · exact test pass5108 (by omega) (by omega)
    by_cases bound5236 : p < 5364
    · exact test pass5236 (by omega) (by omega)
    by_cases bound5364 : p < 5492
    · exact test pass5364 (by omega) (by omega)
    by_cases bound5492 : p < 5620
    · exact test pass5492 (by omega) (by omega)
    by_cases bound5620 : p < 5748
    · exact test pass5620 (by omega) (by omega)
    by_cases bound5748 : p < 5876
    · exact test pass5748 (by omega) (by omega)
    by_cases bound5876 : p < 6004
    · exact test pass5876 (by omega) (by omega)
    exact test pass6004 (by omega) (by omega)
  simpa [pairListed,mod3,wheel_prime pr (by omega),wheel_prime qr (by omega)] using good

end Erdos1052Cutoff

namespace Erdos1052Cutoff



private def trial_274177_3319 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6637, 8191, 16381, 37657, 106207, 131071, 212383, 228223, 262111, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3319 {n : ℕ} (h : Conditions n 3319 274177 false) : False :=
  exclude_trial h trial_274177_3319 (by decide +kernel)

private def trial_274177_3331 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6661, 8191, 16381, 26647, 37657, 106591, 131071, 213181, 228223, 262111, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3331 {n : ℕ} (h : Conditions n 3331 274177 false) : False :=
  exclude_trial h trial_274177_3331 (by decide +kernel)

private def trial_274177_3391 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 8191, 16381, 27127, 37657, 128857, 131071, 216991, 228223, 257713, 262111, 433981, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3391 {n : ℕ} (h : Conditions n 3391 274177 false) : False :=
  exclude_trial h trial_274177_3391 (by decide +kernel)

private def trial_274177_3499 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6997, 8191, 16381, 37657, 131071, 132961, 223903, 228223, 262111, 265921, 524221, 524287, 531841, 531847]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3499 {n : ℕ} (h : Conditions n 3499 274177 false) : False :=
  exclude_trial h trial_274177_3499 (by decide +kernel)

private def trial_274177_3529 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7057, 8191, 16381, 37657, 112927, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3529 {n : ℕ} (h : Conditions n 3529 274177 false) : False :=
  exclude_trial h trial_274177_3529 (by decide +kernel)

private def trial_274177_3607 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7213, 8191, 16381, 37657, 131071, 228223, 262111, 274093]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3607 {n : ℕ} (h : Conditions n 3607 274177 false) : False :=
  exclude_trial h trial_274177_3607 (by decide +kernel)

private def trial_274177_3697 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7393, 8191, 16381, 37657, 131071, 228223, 262111, 280933]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3697 {n : ℕ} (h : Conditions n 3697 274177 false) : False :=
  exclude_trial h trial_274177_3697 (by decide +kernel)

private def trial_274177_3709 : Trial := ⟨1500000,20,[3, 5, 7, 19, 31, 223, 991, 1783, 7417, 8191, 16381, 29671, 37657, 59341, 118681, 118687, 131071, 228223, 237343, 237361, 237373, 262111, 474751, 524221, 524287, 622477, 949471, 1048447, 1048573, 1127383, 1244953]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3709 {n : ℕ} (h : Conditions n 3709 274177 false) : False :=
  exclude_trial h trial_274177_3709 (by decide +kernel)

private def trial_274177_3739 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7477, 8191, 16381, 37657, 131071, 228223, 239263, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3739 {n : ℕ} (h : Conditions n 3739 274177 false) : False :=
  exclude_trial h trial_274177_3739 (by decide +kernel)

private def trial_274177_3769 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 7537, 8191, 15073, 16381, 37657, 120607, 131071, 228223, 241183, 262111, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3769 {n : ℕ} (h : Conditions n 3769 274177 false) : False :=
  exclude_trial h trial_274177_3769 (by decide +kernel)

private def trial_274177_3877 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7753, 8191, 16381, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3877 {n : ℕ} (h : Conditions n 3877 274177 false) : False :=
  exclude_trial h trial_274177_3877 (by decide +kernel)

private def trial_274177_3967 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7933, 8191, 16381, 37657, 63463, 126943, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_3967 {n : ℕ} (h : Conditions n 3967 274177 false) : False :=
  exclude_trial h trial_274177_3967 (by decide +kernel)

private def trial_274177_4027 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8053, 8191, 16381, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4027 {n : ℕ} (h : Conditions n 4027 274177 false) : False :=
  exclude_trial h trial_274177_4027 (by decide +kernel)

private def trial_274177_4051 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8101, 8191, 16381, 37657, 129631, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4051 {n : ℕ} (h : Conditions n 4051 274177 false) : False :=
  exclude_trial h trial_274177_4051 (by decide +kernel)

private def trial_274177_4111 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8221, 16381, 32887, 37657, 131071, 156217, 228223, 262111, 263071, 312397, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4111 {n : ℕ} (h : Conditions n 4111 274177 false) : False :=
  exclude_trial h trial_274177_4111 (by decide +kernel)

private def trial_274177_4159 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8317, 16381, 16633, 37657, 131071, 133087, 228223, 262111, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4159 {n : ℕ} (h : Conditions n 4159 274177 false) : False :=
  exclude_trial h trial_274177_4159 (by decide +kernel)

private def trial_274177_4177 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8353, 16381, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4177 {n : ℕ} (h : Conditions n 4177 274177 false) : False :=
  exclude_trial h trial_274177_4177 (by decide +kernel)

private def trial_274177_4231 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8461, 16381, 16921, 37657, 131071, 135367, 135391, 228223, 262111, 524221, 524287, 622477, 642997]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4231 {n : ℕ} (h : Conditions n 4231 274177 false) : False :=
  exclude_trial h trial_274177_4231 (by decide +kernel)

private def trial_274177_4261 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8521, 16381, 17041, 37657, 131071, 136327, 136351, 228223, 262111, 323797, 524221, 524287, 622477, 647557, 647593]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4261 {n : ℕ} (h : Conditions n 4261 274177 false) : False :=
  exclude_trial h trial_274177_4261 (by decide +kernel)

private def trial_274177_4339 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8677, 16381, 37657, 131071, 164881, 228223, 262111, 277663, 329761]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4339 {n : ℕ} (h : Conditions n 4339 274177 false) : False :=
  exclude_trial h trial_274177_4339 (by decide +kernel)

private def trial_274177_4357 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8713, 16381, 37657, 131071, 139423, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4357 {n : ℕ} (h : Conditions n 4357 274177 false) : False :=
  exclude_trial h trial_274177_4357 (by decide +kernel)

private def trial_274177_4447 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8893, 16381, 37657, 71143, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4447 {n : ℕ} (h : Conditions n 4447 274177 false) : False :=
  exclude_trial h trial_274177_4447 (by decide +kernel)

private def trial_274177_4507 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9013, 16381, 37657, 72103, 131071, 144223, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4507 {n : ℕ} (h : Conditions n 4507 274177 false) : False :=
  exclude_trial h trial_274177_4507 (by decide +kernel)

private def trial_274177_4567 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9133, 16381, 37657, 73063, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4567 {n : ℕ} (h : Conditions n 4567 274177 false) : False :=
  exclude_trial h trial_274177_4567 (by decide +kernel)

private def trial_274177_4591 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9181, 16381, 37657, 131071, 174457, 228223, 262111, 293791]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4591 {n : ℕ} (h : Conditions n 4591 274177 false) : False :=
  exclude_trial h trial_274177_4591 (by decide +kernel)

private def trial_274177_4621 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9241, 16381, 18481, 37657, 131071, 228223, 262111, 351157, 524221, 524287, 591391]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4621 {n : ℕ} (h : Conditions n 4621 274177 false) : False :=
  exclude_trial h trial_274177_4621 (by decide +kernel)

private def trial_274177_4639 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9277, 16381, 18553, 37657, 131071, 228223, 262111, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4639 {n : ℕ} (h : Conditions n 4639 274177 false) : False :=
  exclude_trial h trial_274177_4639 (by decide +kernel)

private def trial_274177_4801 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9601, 16381, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4801 {n : ℕ} (h : Conditions n 4801 274177 false) : False :=
  exclude_trial h trial_274177_4801 (by decide +kernel)

private def trial_274177_4831 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9661, 16381, 37657, 131071, 154591, 183577, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4831 {n : ℕ} (h : Conditions n 4831 274177 false) : False :=
  exclude_trial h trial_274177_4831 (by decide +kernel)

private def trial_274177_4861 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9721, 16381, 19441, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4861 {n : ℕ} (h : Conditions n 4861 274177 false) : False :=
  exclude_trial h trial_274177_4861 (by decide +kernel)

private def trial_274177_4909 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9817, 16381, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4909 {n : ℕ} (h : Conditions n 4909 274177 false) : False :=
  exclude_trial h trial_274177_4909 (by decide +kernel)

private def trial_274177_4951 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9901, 16381, 19801, 37657, 39607, 131071, 158407, 188137, 228223, 262111, 376237, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4951 {n : ℕ} (h : Conditions n 4951 274177 false) : False :=
  exclude_trial h trial_274177_4951 (by decide +kernel)

private def trial_274177_4987 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9973, 16381, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_4987 {n : ℕ} (h : Conditions n 4987 274177 false) : False :=
  exclude_trial h trial_274177_4987 (by decide +kernel)

private def trial_274177_5167 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10333, 16381, 37657, 131071, 165343, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5167 {n : ℕ} (h : Conditions n 5167 274177 false) : False :=
  exclude_trial h trial_274177_5167 (by decide +kernel)

private def trial_274177_5179 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10357, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5179 {n : ℕ} (h : Conditions n 5179 274177 false) : False :=
  exclude_trial h trial_274177_5179 (by decide +kernel)

private def trial_274177_5227 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10453, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5227 {n : ℕ} (h : Conditions n 5227 274177 false) : False :=
  exclude_trial h trial_274177_5227 (by decide +kernel)

private def trial_274177_5419 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10837, 16381, 21673, 37657, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5419 {n : ℕ} (h : Conditions n 5419 274177 false) : False :=
  exclude_trial h trial_274177_5419 (by decide +kernel)

private def trial_274177_5431 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10861, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5431 {n : ℕ} (h : Conditions n 5431 274177 false) : False :=
  exclude_trial h trial_274177_5431 (by decide +kernel)

private def trial_274177_5479 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10957, 16381, 37657, 131071, 175327, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5479 {n : ℕ} (h : Conditions n 5479 274177 false) : False :=
  exclude_trial h trial_274177_5479 (by decide +kernel)

private def trial_274177_5557 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11113, 16381, 37657, 88903, 131071, 177823, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5557 {n : ℕ} (h : Conditions n 5557 274177 false) : False :=
  exclude_trial h trial_274177_5557 (by decide +kernel)

private def trial_274177_5581 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11161, 16381, 37657, 44647, 89293, 131071, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5581 {n : ℕ} (h : Conditions n 5581 274177 false) : False :=
  exclude_trial h trial_274177_5581 (by decide +kernel)

private def trial_274177_5659 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11317, 16381, 37657, 131071, 181087, 228223, 262111, 362143]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5659 {n : ℕ} (h : Conditions n 5659 274177 false) : False :=
  exclude_trial h trial_274177_5659 (by decide +kernel)

private def trial_274177_5749 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11497, 16381, 22993, 37657, 131071, 183943, 218461, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5749 {n : ℕ} (h : Conditions n 5749 274177 false) : False :=
  exclude_trial h trial_274177_5749 (by decide +kernel)

private def trial_274177_5839 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11677, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5839 {n : ℕ} (h : Conditions n 5839 274177 false) : False :=
  exclude_trial h trial_274177_5839 (by decide +kernel)

private def trial_274177_5851 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11701, 16381, 37657, 46807, 93607, 131071, 222337, 228223, 262111]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_5851 {n : ℕ} (h : Conditions n 5851 274177 false) : False :=
  exclude_trial h trial_274177_5851 (by decide +kernel)

private def trial_137089_3319 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6637, 8191, 16381, 37657, 106207, 131071, 212383, 228223, 262111, 274177, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3319 {n : ℕ} (h : Conditions n 3319 137089 false) : False :=
  exclude_trial h trial_137089_3319 (by decide +kernel)

private def trial_137089_3331 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6661, 8191, 16381, 26647, 37657, 106591, 131071, 213181, 228223, 262111, 274177, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3331 {n : ℕ} (h : Conditions n 3331 137089 false) : False :=
  exclude_trial h trial_137089_3331 (by decide +kernel)

private def trial_137089_3391 : Trial := ⟨1000000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6781, 8191, 16381, 27127, 37657, 128857, 131071, 216991, 228223, 257713, 262111, 274177, 433981, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3391 {n : ℕ} (h : Conditions n 3391 137089 false) : False :=
  exclude_trial h trial_137089_3391 (by decide +kernel)

private def trial_137089_3499 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 6997, 8191, 16381, 37657, 131071, 132961, 223903, 228223, 262111, 265921, 274177, 524221, 524287, 531841, 531847]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3499 {n : ℕ} (h : Conditions n 3499 137089 false) : False :=
  exclude_trial h trial_137089_3499 (by decide +kernel)

private def trial_137089_3529 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7057, 8191, 16381, 37657, 112927, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3529 {n : ℕ} (h : Conditions n 3529 137089 false) : False :=
  exclude_trial h trial_137089_3529 (by decide +kernel)

private def trial_137089_3607 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7213, 8191, 16381, 37657, 131071, 228223, 262111, 274093, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3607 {n : ℕ} (h : Conditions n 3607 137089 false) : False :=
  exclude_trial h trial_137089_3607 (by decide +kernel)

private def trial_137089_3697 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7393, 8191, 16381, 37657, 131071, 228223, 262111, 274177, 280933]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3697 {n : ℕ} (h : Conditions n 3697 137089 false) : False :=
  exclude_trial h trial_137089_3697 (by decide +kernel)

private def trial_137089_3709 : Trial := ⟨1500000,20,[3, 5, 7, 19, 31, 223, 991, 1783, 7417, 8191, 16381, 29671, 37657, 59341, 118681, 118687, 131071, 228223, 237343, 237361, 237373, 262111, 274177, 474751, 524221, 524287, 622477, 949471, 1048447, 1048573, 1127383, 1244953]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3709 {n : ℕ} (h : Conditions n 3709 137089 false) : False :=
  exclude_trial h trial_137089_3709 (by decide +kernel)

private def trial_137089_3739 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7477, 8191, 16381, 37657, 131071, 228223, 239263, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3739 {n : ℕ} (h : Conditions n 3739 137089 false) : False :=
  exclude_trial h trial_137089_3739 (by decide +kernel)

private def trial_137089_3769 : Trial := ⟨1000000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 7537, 8191, 15073, 16381, 37657, 120607, 131071, 228223, 241183, 262111, 274177, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3769 {n : ℕ} (h : Conditions n 3769 137089 false) : False :=
  exclude_trial h trial_137089_3769 (by decide +kernel)

private def trial_137089_3877 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 7753, 8191, 16381, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3877 {n : ℕ} (h : Conditions n 3877 137089 false) : False :=
  exclude_trial h trial_137089_3877 (by decide +kernel)

private def trial_137089_3967 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 7933, 8191, 16381, 37657, 63463, 126943, 131071, 228223, 262111, 274177, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_3967 {n : ℕ} (h : Conditions n 3967 137089 false) : False :=
  exclude_trial h trial_137089_3967 (by decide +kernel)

private def trial_137089_4027 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8053, 8191, 16381, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4027 {n : ℕ} (h : Conditions n 4027 137089 false) : False :=
  exclude_trial h trial_137089_4027 (by decide +kernel)

private def trial_137089_4051 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8101, 8191, 16381, 37657, 129631, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4051 {n : ℕ} (h : Conditions n 4051 137089 false) : False :=
  exclude_trial h trial_137089_4051 (by decide +kernel)

private def trial_137089_4111 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8221, 16381, 32887, 37657, 131071, 156217, 228223, 262111, 263071, 274177, 312397, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4111 {n : ℕ} (h : Conditions n 4111 137089 false) : False :=
  exclude_trial h trial_137089_4111 (by decide +kernel)

private def trial_137089_4159 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8317, 16381, 16633, 37657, 131071, 133087, 228223, 262111, 274177, 524221, 524287, 622477, 632053]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4159 {n : ℕ} (h : Conditions n 4159 137089 false) : False :=
  exclude_trial h trial_137089_4159 (by decide +kernel)

private def trial_137089_4177 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8353, 16381, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4177 {n : ℕ} (h : Conditions n 4177 137089 false) : False :=
  exclude_trial h trial_137089_4177 (by decide +kernel)

private def trial_137089_4231 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8461, 16381, 16921, 37657, 131071, 135367, 135391, 228223, 262111, 274177, 524221, 524287, 622477, 642997]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4231 {n : ℕ} (h : Conditions n 4231 137089 false) : False :=
  exclude_trial h trial_137089_4231 (by decide +kernel)

private def trial_137089_4261 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8521, 16381, 17041, 37657, 131071, 136327, 136351, 228223, 262111, 274177, 323797, 524221, 524287, 622477, 647557, 647593]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4261 {n : ℕ} (h : Conditions n 4261 137089 false) : False :=
  exclude_trial h trial_137089_4261 (by decide +kernel)

private def trial_137089_4339 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8677, 16381, 37657, 131071, 164881, 228223, 262111, 274177, 277663, 329761]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4339 {n : ℕ} (h : Conditions n 4339 137089 false) : False :=
  exclude_trial h trial_137089_4339 (by decide +kernel)

private def trial_137089_4357 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8713, 16381, 37657, 131071, 139423, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4357 {n : ℕ} (h : Conditions n 4357 137089 false) : False :=
  exclude_trial h trial_137089_4357 (by decide +kernel)

private def trial_137089_4447 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 8893, 16381, 37657, 71143, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4447 {n : ℕ} (h : Conditions n 4447 137089 false) : False :=
  exclude_trial h trial_137089_4447 (by decide +kernel)

private def trial_137089_4507 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9013, 16381, 37657, 72103, 131071, 144223, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4507 {n : ℕ} (h : Conditions n 4507 137089 false) : False :=
  exclude_trial h trial_137089_4507 (by decide +kernel)

private def trial_137089_4567 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9133, 16381, 37657, 73063, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4567 {n : ℕ} (h : Conditions n 4567 137089 false) : False :=
  exclude_trial h trial_137089_4567 (by decide +kernel)

private def trial_137089_4591 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9181, 16381, 37657, 131071, 174457, 228223, 262111, 274177, 293791]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4591 {n : ℕ} (h : Conditions n 4591 137089 false) : False :=
  exclude_trial h trial_137089_4591 (by decide +kernel)

private def trial_137089_4621 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9241, 16381, 18481, 37657, 131071, 228223, 262111, 274177, 351157, 524221, 524287, 591391]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4621 {n : ℕ} (h : Conditions n 4621 137089 false) : False :=
  exclude_trial h trial_137089_4621 (by decide +kernel)

private def trial_137089_4639 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9277, 16381, 18553, 37657, 131071, 228223, 262111, 274177, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4639 {n : ℕ} (h : Conditions n 4639 137089 false) : False :=
  exclude_trial h trial_137089_4639 (by decide +kernel)

private def trial_137089_4801 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9601, 16381, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4801 {n : ℕ} (h : Conditions n 4801 137089 false) : False :=
  exclude_trial h trial_137089_4801 (by decide +kernel)

private def trial_137089_4831 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9661, 16381, 37657, 131071, 154591, 183577, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4831 {n : ℕ} (h : Conditions n 4831 137089 false) : False :=
  exclude_trial h trial_137089_4831 (by decide +kernel)

private def trial_137089_4861 : Trial := ⟨600000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9721, 16381, 19441, 37657, 131071, 228223, 262111, 274177, 524221, 524287]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4861 {n : ℕ} (h : Conditions n 4861 137089 false) : False :=
  exclude_trial h trial_137089_4861 (by decide +kernel)

private def trial_137089_4909 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9817, 16381, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4909 {n : ℕ} (h : Conditions n 4909 137089 false) : False :=
  exclude_trial h trial_137089_4909 (by decide +kernel)

private def trial_137089_4951 : Trial := ⟨800000,19,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9901, 16381, 19801, 37657, 39607, 131071, 158407, 188137, 228223, 262111, 274177, 376237, 524221, 524287, 622477]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4951 {n : ℕ} (h : Conditions n 4951 137089 false) : False :=
  exclude_trial h trial_137089_4951 (by decide +kernel)

private def trial_137089_4987 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 9973, 16381, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_4987 {n : ℕ} (h : Conditions n 4987 137089 false) : False :=
  exclude_trial h trial_137089_4987 (by decide +kernel)

private def trial_137089_5167 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10333, 16381, 37657, 131071, 165343, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5167 {n : ℕ} (h : Conditions n 5167 137089 false) : False :=
  exclude_trial h trial_137089_5167 (by decide +kernel)

private def trial_137089_5179 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10357, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5179 {n : ℕ} (h : Conditions n 5179 137089 false) : False :=
  exclude_trial h trial_137089_5179 (by decide +kernel)

private def trial_137089_5227 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10453, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5227 {n : ℕ} (h : Conditions n 5227 137089 false) : False :=
  exclude_trial h trial_137089_5227 (by decide +kernel)

private def trial_137089_5419 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10837, 16381, 21673, 37657, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5419 {n : ℕ} (h : Conditions n 5419 137089 false) : False :=
  exclude_trial h trial_137089_5419 (by decide +kernel)

private def trial_137089_5431 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10861, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5431 {n : ℕ} (h : Conditions n 5431 137089 false) : False :=
  exclude_trial h trial_137089_5431 (by decide +kernel)

private def trial_137089_5479 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 10957, 16381, 37657, 131071, 175327, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5479 {n : ℕ} (h : Conditions n 5479 137089 false) : False :=
  exclude_trial h trial_137089_5479 (by decide +kernel)

private def trial_137089_5557 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11113, 16381, 37657, 88903, 131071, 177823, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5557 {n : ℕ} (h : Conditions n 5557 137089 false) : False :=
  exclude_trial h trial_137089_5557 (by decide +kernel)

private def trial_137089_5581 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11161, 16381, 37657, 44647, 89293, 131071, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5581 {n : ℕ} (h : Conditions n 5581 137089 false) : False :=
  exclude_trial h trial_137089_5581 (by decide +kernel)

private def trial_137089_5659 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11317, 16381, 37657, 131071, 181087, 228223, 262111, 274177, 362143]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5659 {n : ℕ} (h : Conditions n 5659 137089 false) : False :=
  exclude_trial h trial_137089_5659 (by decide +kernel)

private def trial_137089_5749 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11497, 16381, 22993, 37657, 131071, 183943, 218461, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5749 {n : ℕ} (h : Conditions n 5749 137089 false) : False :=
  exclude_trial h trial_137089_5749 (by decide +kernel)

private def trial_137089_5839 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11677, 16381, 37657, 131071, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5839 {n : ℕ} (h : Conditions n 5839 137089 false) : False :=
  exclude_trial h trial_137089_5839 (by decide +kernel)

private def trial_137089_5851 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 11701, 16381, 37657, 46807, 93607, 131071, 222337, 228223, 262111, 274177]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_5851 {n : ℕ} (h : Conditions n 5851 137089 false) : False :=
  exclude_trial h trial_137089_5851 (by decide +kernel)

private def trial_137089_6037 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 12073, 16381, 37657, 131071, 193183, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_6037 {n : ℕ} (h : Conditions n 6037 137089 false) : False :=
  exclude_trial h trial_137089_6037 (by decide +kernel)

private def trial_137089_6079 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 12157, 16381, 37657, 131071, 194527, 228223, 231001, 262111, 274177, 389023]⟩
set_option maxRecDepth 16384 in
theorem ruled_137089_6079 {n : ℕ} (h : Conditions n 6079 137089 false) : False :=
  exclude_trial h trial_137089_6079 (by decide +kernel)

private def trial_274177_6037 : Trial := ⟨250000,17,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 12073, 16381, 37657, 131071, 193183, 228223]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_6037 {n : ℕ} (h : Conditions n 6037 274177 false) : False :=
  exclude_trial h trial_274177_6037 (by decide +kernel)

private def trial_274177_6079 : Trial := ⟨400000,18,[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 12157, 16381, 37657, 131071, 194527, 228223, 231001, 262111, 389023]⟩
set_option maxRecDepth 16384 in
theorem ruled_274177_6079 {n : ℕ} (h : Conditions n 6079 274177 false) : False :=
  exclude_trial h trial_274177_6079 (by decide +kernel)

end Erdos1052Cutoff

namespace Erdos1052Cutoff

private theorem all_absent_274177 {p n : ℕ} (h : Conditions n p 274177 false)
    (hp : p ∈ no7927Candidates) : False := by
  simp only [no7927Candidates,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruled_274177_3319 h
  · exact ruled_274177_3331 h
  · exact ruled_274177_3391 h
  · exact ruled_274177_3499 h
  · exact ruled_274177_3529 h
  · exact ruled_274177_3607 h
  · exact ruled_274177_3697 h
  · exact ruled_274177_3709 h
  · exact ruled_274177_3739 h
  · exact ruled_274177_3769 h
  · exact ruled_274177_3877 h
  · exact ruled_274177_3967 h
  · exact ruled_274177_4027 h
  · exact ruled_274177_4051 h
  · exact ruled_274177_4111 h
  · exact ruled_274177_4159 h
  · exact ruled_274177_4177 h
  · exact ruled_274177_4231 h
  · exact ruled_274177_4261 h
  · exact ruled_274177_4339 h
  · exact ruled_274177_4357 h
  · exact ruled_274177_4447 h
  · exact ruled_274177_4507 h
  · exact ruled_274177_4567 h
  · exact ruled_274177_4591 h
  · exact ruled_274177_4621 h
  · exact ruled_274177_4639 h
  · exact ruled_274177_4801 h
  · exact ruled_274177_4831 h
  · exact ruled_274177_4861 h
  · exact ruled_274177_4909 h
  · exact ruled_274177_4951 h
  · exact ruled_274177_4987 h
  · exact ruled_274177_5167 h
  · exact ruled_274177_5179 h
  · exact ruled_274177_5227 h
  · exact ruled_274177_5419 h
  · exact ruled_274177_5431 h
  · exact ruled_274177_5479 h
  · exact ruled_274177_5557 h
  · exact ruled_274177_5581 h
  · exact ruled_274177_5659 h
  · exact ruled_274177_5749 h
  · exact ruled_274177_5839 h
  · exact ruled_274177_5851 h
  · exact ruled_274177_6037 h
  · exact ruled_274177_6079 h

private theorem all_absent_137089 {p n : ℕ} (h : Conditions n p 137089 false)
    (hp : p ∈ no7927Candidates) : False := by
  simp only [no7927Candidates,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruled_137089_3319 h
  · exact ruled_137089_3331 h
  · exact ruled_137089_3391 h
  · exact ruled_137089_3499 h
  · exact ruled_137089_3529 h
  · exact ruled_137089_3607 h
  · exact ruled_137089_3697 h
  · exact ruled_137089_3709 h
  · exact ruled_137089_3739 h
  · exact ruled_137089_3769 h
  · exact ruled_137089_3877 h
  · exact ruled_137089_3967 h
  · exact ruled_137089_4027 h
  · exact ruled_137089_4051 h
  · exact ruled_137089_4111 h
  · exact ruled_137089_4159 h
  · exact ruled_137089_4177 h
  · exact ruled_137089_4231 h
  · exact ruled_137089_4261 h
  · exact ruled_137089_4339 h
  · exact ruled_137089_4357 h
  · exact ruled_137089_4447 h
  · exact ruled_137089_4507 h
  · exact ruled_137089_4567 h
  · exact ruled_137089_4591 h
  · exact ruled_137089_4621 h
  · exact ruled_137089_4639 h
  · exact ruled_137089_4801 h
  · exact ruled_137089_4831 h
  · exact ruled_137089_4861 h
  · exact ruled_137089_4909 h
  · exact ruled_137089_4951 h
  · exact ruled_137089_4987 h
  · exact ruled_137089_5167 h
  · exact ruled_137089_5179 h
  · exact ruled_137089_5227 h
  · exact ruled_137089_5419 h
  · exact ruled_137089_5431 h
  · exact ruled_137089_5479 h
  · exact ruled_137089_5557 h
  · exact ruled_137089_5581 h
  · exact ruled_137089_5659 h
  · exact ruled_137089_5749 h
  · exact ruled_137089_5839 h
  · exact ruled_137089_5851 h
  · exact ruled_137089_6037 h
  · exact ruled_137089_6079 h

theorem force_7927 {n p b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (shape : S = {p,b,67280421310721})
    (lo : 3188 ≤ p) (pr : p.Prime) (fixed : b = 137089 ∨ b = 274177)
    (a64 : 64 ≤ padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q ∈ core)
    (anchor : ∀ q ∈ core, q ∣ n)
    (pair : let q := if p % 3 = 1 then 2*p-1 else 4*p-1
            q.Prime ∧ (¬ (7927 ∣ n ∧ ¬7927^2 ∣ n) → q+1 < 12223)) :
    7927 ∣ n ∧ ¬7927^2 ∣ n := by
  by_contra no
  have actual : Conditions n p b false := actual_conditions h hs shape (by omega) fixed a64 small
    anchor (fun yes ↦ (no yes).elim)
  change (if p % 3 = 1 then 2*p-1 else 4*p-1).Prime ∧ _ at pair
  rcases pair with ⟨qr,cap⟩
  specialize cap no
  by_cases mod3 : p % 3 = 1
  · simp only [if_pos mod3] at qr cap
    have candidate := no7927_list lo (by omega) mod3 pr qr
    rcases fixed with rfl | rfl
    · exact all_absent_137089 actual candidate
    · exact all_absent_274177 actual candidate
  · simp only [if_neg mod3] at cap
    omega

end Erdos1052Cutoff

namespace Erdos1052Cutoff

theorem floor_base {p b : ℕ} (h : (if b = 137089 then 3225 else 3188) ≤ p) : 3188 ≤ p := by
  split at h <;> omega

private theorem valuation_ge {a : ℕ} (h : a % 128 = 64) : 64 ≤ a := by omega

private theorem missing_cap {q b : ℕ} {Z : Prop} [Decidable Z] (no : ¬Z)
    (cap : q+1 < (if Z then (if b=137089 then 25179 else 24073) else (if b=137089 then 12222 else 11955))) :
    q+1 < 12223 := by
  rw [if_neg no] at cap
  split at cap <;> omega

private theorem core_divisors {n : ℕ}
    (hd : 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) :
    ∀ r ∈ core, r ∣ n := by
  simpa only [core,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] using hd

private theorem core_member {q : ℕ}
    (h : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    q = 2 ∨ q ∈ core := by
  simpa only [core,List.mem_cons,List.mem_nil_iff,or_false] using h

theorem simple_from_partner {n p b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (shape : S = {p,b,67280421310721})
    (lo : 3188 ≤ p) (pr : p.Prime) (fixed : b = 137089 ∨ b = 274177)
    (a : padicValNat 2 n % 128 = 64)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (known : 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n)
    (pair : let q := if p%3 = 1 then 2*p-1 else 4*p-1
            q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧
            q+1 < (if 7927 ∣ n ∧ ¬7927^2 ∣ n then
              (if b = 137089 then 25179 else 24073) else (if b = 137089 then 12222 else 11955))) :
    7927 ∣ n ∧ ¬7927^2 ∣ n := by
  let q := if p%3 = 1 then 2*p-1 else 4*p-1
  have qr : q.Prime := pair.1
  have cap : ¬ (7927 ∣ n ∧ ¬7927^2 ∣ n) → q+1 < 12223 :=
    fun no ↦ missing_cap (q := q) (b := b) no pair.2.2.2
  exact force_7927 h hs shape lo pr fixed (valuation_ge a)
    (fun _ pr dv lt ↦ core_member (small _ pr dv lt)) (core_divisors known) ⟨qr,cap⟩

end Erdos1052Cutoff

-- Fixed p when 274177 occurs to positive multiplicity divisible by eight.
def H1 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    3 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (S.card = 3 → (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) ∧
      256 ∣ n.factorization 67280421310721 ∧ 2048 ∣ n.factorization 274177 ∧ 3188 ≤ p ∧ (7927 ∣ n ∧ ¬7927^2 ∣ n) ∧
      (let q := if p % 3 = 1 then 2*p-1 else 4*p-1
       q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧ q+1 < 24073)) → padicValNat 2 n ≤ A

-- Fixed p when 274177 has odd multiplicity and 137089 has positive multiplicity divisible by eight.
def H2 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    3 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (137089 ^ 8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177)) →
    (S.card = 3 → (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) ∧
      256 ∣ n.factorization 67280421310721 ∧ n.factorization 274177 = 1 ∧ 8192 ∣ n.factorization 137089 ∧ 3225 ≤ p ∧ (7927 ∣ n ∧ ¬7927^2 ∣ n) ∧
      (let q := if p % 3 = 1 then 2*p-1 else 4*p-1
       q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧ q+1 < 25179)) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro h1 h2
  let T := (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089)
  choose B1 HB1 using fun p : ↥T ↦ h1 p.1 p.2
  choose B2 HB2 using fun p : ↥T ↦ h2 p.1 p.2
  refine ⟨max (Finset.univ.sup B1) (Finset.univ.sup B2), ?_⟩
  intro n hn _ S hS hz upper _ h3 h5 h7 h19 residue _ _ h31 small h223 h991 h1783 a48 lower hcard ha hb
  obtain ⟨hQ, cases⟩ := forced_eighth_powers hn hS (fun z zs ↦ (hz z zs).2) upper hcard ha h19 small
  have hQmem : 67280421310721 ∈ S := (hS _).mpr ⟨prime_67280421310721, by decide,
    (pow_dvd_pow 67280421310721 (by decide : 2 ≤ 8)).trans hQ.1⟩
  have hbmem : 137089 ∈ S ∨ 274177 ∈ S := by
    rcases hb with hA | hB
    · exact Or.inr ((hS _).mpr ⟨by norm_num, by decide, hA⟩)
    · exact Or.inl ((hS _).mpr ⟨by norm_num, by decide, hB⟩)
  obtain ⟨out, inside⟩ := PrimeKernelBudget.required_product hn hS hz upper small
    ⟨h5, h19, h223, h991, h1783⟩ (le_trans (by decide : 20 ≤ 48) a48) hcard
  obtain ⟨size3, size, p, pS, pl, pu, pne, least, whenOut⟩ := PrimeKernelBudget.least_prime_limits
    hQmem hbmem (fun z zs ↦ (hz z zs).2) upper out inside
  have pc : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pl, pu⟩, ((hS p).mp pS).1, pne⟩
  let t : ↥T := ⟨p, pc⟩
  have sieve := exponent_sieve hn hS hz upper ha h5 small hb
  have triple {b : ℕ} (fixed : b = 137089 ∨ b = 274177) (mem : b ∈ S) (e8 : 8 ∣ n.factorization b) :=
    Triple.triple_consequences hn hS (fun r rs ↦ (hz r rs).1) h5 h19 ha small pS hQmem mem
      pl pu pne fixed lower hQ.2 e8
  have companion {b : ℕ} (fixed : b = 137089 ∨ b = 274177) (mem : b ∈ S) (size : S.card = 3) := by
    obtain ⟨shape, cap⟩ := Triple.triple_shape pS hQmem mem size pl pu pne fixed lower
    have floor := PrimeKernelBudget.third_prime_floor shape pl cap fixed upper
    have pair := PrimeKernelBudget.partner_test hn hS hz upper small ⟨h5,h19,h223,h991,h1783⟩
      (le_trans (by decide : 20 ≤ 48) a48) shape pl cap fixed
    have p3188 := Erdos1052Cutoff.floor_base floor
    have once := Erdos1052Cutoff.simple_from_partner hn hS shape p3188 ((hS p).mp pS).1 fixed ha
      small ⟨h3,h5,h7,h19,h31,h223,h991,h1783⟩ pair
    simp only [if_pos once] at pair
    exact And.intro floor (And.intro once pair)
  rcases cases with evenCase | oddCase
  · have hbnd := HB1 t n hn S hS hz upper residue small ⟨h3,h5,h7,h19,h31,h223,h991,h1783⟩
      lower ha sieve size3 size whenOut pS least hQ evenCase (fun count ↦ by
        have mem := (hS 274177).mpr ⟨by norm_num, by decide,
          (pow_dvd_pow 274177 (by decide : 2 ≤ 8)).trans evenCase.1⟩
        obtain ⟨rough, largeQ, evenResult, oddResult⟩ := triple (Or.inr rfl) mem evenCase.2 count
        obtain ⟨floor, once, pair⟩ := companion (Or.inr rfl) mem count
        exact ⟨rough, largeQ, evenResult rfl, floor, once, pair⟩)
    exact hbnd.trans ((Finset.le_sup (f := B1) (Finset.mem_univ t)).trans (le_max_left _ _))
  · have hbnd := HB2 t n hn S hS hz upper residue small ⟨h3,h5,h7,h19,h31,h223,h991,h1783⟩
      lower ha sieve size3 size whenOut pS least hQ oddCase (fun count ↦ by
        have mem := (hS 137089).mpr ⟨by norm_num, by decide,
          (pow_dvd_pow 137089 (by decide : 2 ≤ 8)).trans oddCase.1⟩
        obtain ⟨rough, largeQ, evenResult, oddResult⟩ := triple (Or.inl rfl) mem oddCase.2.1 count
        obtain ⟨floor, once, pair⟩ := companion (Or.inl rfl) mem count
        exact ⟨rough, largeQ, (oddResult rfl).1, (oddResult rfl).2, floor, once, pair⟩)
    exact hbnd.trans ((Finset.le_sup (f := B2) (Finset.mem_univ t)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
