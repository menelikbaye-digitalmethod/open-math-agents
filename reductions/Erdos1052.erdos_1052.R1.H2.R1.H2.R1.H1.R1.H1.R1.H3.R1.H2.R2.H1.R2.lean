import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2
import Mathlib

/-!
# Multiplicities of the large Fermat factor and the other repeated primes

The residue class of the exponent of 67280421310721 forces specific additional
primes to divide the unitary-perfect number with even multiplicity. The
strict product lower bound then requires another repeated prime. In the
remaining class, forbidden small divisors eliminate three exponent classes.
For each of four three-prime supports, finite divisibility chains give an
explicit power of two dividing the third multiplicity.

The Fermat-factor setting is from the parent reduction (#42399). The
four candidate supports come from @mfmiami's adjacent reduction. The
prime-power transfer uses the unitary-divisor identity in the ancestor.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R2

/- Three high dyadic exponent classes of the large Fermat divisor force
additional odd primes to occur with positive even multiplicity. -/

namespace FermatForcing

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2 (prime_67280421310721)

/-- Odd multiples preserve plus-one divisibility; the unitary product identity
puts every odd prime divisor of that component into `n`. This uses the
component propagation argument from the adjacent fixed-prime reduction. -/
theorem factor_hits_n {n x q d m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (hxn : x ∣ n) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hd : q ∣ x ^ d + 1) (he : n.factorization x = d * m) (hm : Odd m) : q ∣ n := by
  have hodd := hm.nat_add_dvd_pow_add_pow (x ^ d) 1
  rw [one_pow, ← pow_mul, ← he] at hodd
  have hmem := Nat.mem_primeFactors.mpr ⟨hx, hxn, hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun t ↦ 1 + t ^ n.factorization t) hmem
  rw [prod_eq_two_mul hn, add_comm] at hprod
  exact (hq.dvd_mul.mp ((hd.trans hodd).trans hprod)).resolve_left hq2

theorem Q_hits_n {n q d m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 67280421310721 ∣ n) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hc : (67280421310721 : ZMod q) ^ d + 1 = 0)
    (he : n.factorization 67280421310721 = d * m) (hm : Odd m) : q ∣ n := by
  apply factor_hits_n hn prime_67280421310721 hQ hq hq2 _ he hm
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact hc

theorem even_of_missing_successor {n p w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hw : w.Prime) (hw2 : ¬w ∣ 2)
    (hsucc : w ∣ p + 1) (hmissing : ¬w ∣ n) :
    0 < n.factorization p ∧ Even (n.factorization p) := by
  refine ⟨hp.factorization_pos_of_dvd hn.2.ne' hpn, ?_⟩
  by_contra hnot
  exact hmissing (factor_hits_n hn hp hpn hw hw2 (d := 1) (by simpa using hsucc)
    (one_mul _).symm (Nat.not_even_iff_odd.mp hnot))

theorem force512 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 67280421310721 ∣ n) (h13 : ¬13 ∣ n)
    (he : n.factorization 67280421310721 % 1024 = 512) :
    0 < n.factorization 109815809 ∧ Even (n.factorization 109815809) := by
  have hq : Nat.Prime 109815809 := by norm_num
  have hd : 109815809 ∣ n := Q_hits_n hn hQ hq (by decide) (d := 512)
    (by reduce_mod_char) (m := 2 * (n.factorization 67280421310721 / 1024) + 1)
    (by omega) ⟨_, rfl⟩
  exact even_of_missing_successor hn hq hd (by decide) (by decide) (by decide) h13

theorem force2048 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 67280421310721 ∣ n) (h41 : ¬41 ∣ n)
    (he : n.factorization 67280421310721 % 4096 = 2048) :
    0 < n.factorization 925697 ∧ Even (n.factorization 925697) := by
  have hq : Nat.Prime 925697 := by norm_num
  have hd : 925697 ∣ n := Q_hits_n hn hQ hq (by decide) (d := 2048)
    (by reduce_mod_char) (m := 2 * (n.factorization 67280421310721 / 4096) + 1)
    (by omega) ⟨_, rfl⟩
  exact even_of_missing_successor hn hq hd (by decide) (by decide) (by decide) h41

theorem force8192 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 67280421310721 ∣ n) (h229 : ¬229 ∣ n) (h131 : ¬131 ∣ n)
    (he : n.factorization 67280421310721 % 16384 = 8192) :
    (0 < n.factorization 3391489 ∧ Even (n.factorization 3391489)) ∧
    ((0 < n.factorization 31948801 ∧ Even (n.factorization 31948801)) ∨
     (0 < n.factorization 15974401 ∧ Even (n.factorization 15974401))) := by
  have prime₁ : Nat.Prime 3391489 := by norm_num
  have prime₂ : Nat.Prime 31948801 := by norm_num
  have prime₃ : Nat.Prime 15974401 := by norm_num
  have hmul : n.factorization 67280421310721 =
      8192 * (2 * (n.factorization 67280421310721 / 16384) + 1) := by omega
  have h₁ := Q_hits_n hn hQ prime₁ (by decide) (by reduce_mod_char) hmul ⟨_, rfl⟩
  have h₂ := Q_hits_n hn hQ prime₂ (by decide) (by reduce_mod_char) hmul ⟨_, rfl⟩
  refine ⟨even_of_missing_successor hn prime₁ h₁ (by norm_num : Nat.Prime 229)
    (by decide) (by decide) h229, ?_⟩
  by_cases h : Even (n.factorization 31948801)
  · exact Or.inl ⟨prime₂.factorization_pos_of_dvd hn.2.ne' h₂, h⟩
  · have h₃ := factor_hits_n hn prime₂ h₂ prime₃ (by decide) (d := 1) (by decide)
        (one_mul _).symm (Nat.not_even_iff_odd.mp h)
    exact Or.inr (even_of_missing_successor hn prime₃ h₃ (by norm_num : Nat.Prime 131)
      (by decide) (by decide) h131)

end FermatForcing

namespace KernelCount

theorem card_lt_of_product_gap {T S : Finset ℕ} {f : ℕ → ℚ} {threshold : ℚ}
    (hsub : T ⊆ S) (hsmall : ∏ z ∈ T, f z ≤ threshold)
    (hlarge : threshold < ∏ z ∈ S, f z) : T.card < S.card := by
  by_contra! hle
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  subst S
  exact (not_lt_of_ge hsmall) hlarge

theorem five_repeats {S : Finset ℕ}
    (hP : 274177 ∈ S) (hQ : 67280421310721 ∈ S) (hR : 3391489 ∈ S)
    (hchoice : 31948801 ∈ S ∨ 15974401 ∈ S)
    (hlarge : (2501 / 2500 : ℚ) < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 5 ≤ S.card := by
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℕ, (r = 31948801 ∨ r = 15974401) ∧ r ∈ S :=
    hchoice.elim (fun h => ⟨_, Or.inl rfl, h⟩) (fun h => ⟨_, Or.inr rfl, h⟩)
  let T : Finset ℕ := {274177, 67280421310721, 3391489, r}
  have sub : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hsize : T.card = 4 := by rcases hr with rfl | rfl <;> decide
  have hsmall : (∏ z ∈ T, (1 + 5 / (z : ℚ))) ≤ 2501 / 2500 := by
    rcases hr with rfl | rfl <;> norm_num [T, Finset.prod_insert]
  have := card_lt_of_product_gap sub hsmall hlarge
  omega

theorem four_repeats {S : Finset ℕ}
    (hP : 274177 ∈ S) (hQ : 67280421310721 ∈ S)
    (hchoice : 109815809 ∈ S ∨ 925697 ∈ S)
    (hlarge : (2501 / 2500 : ℚ) < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 4 ≤ S.card := by
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℕ, (r = 109815809 ∨ r = 925697) ∧ r ∈ S :=
    hchoice.elim (fun h => ⟨_, Or.inl rfl, h⟩) (fun h => ⟨_, Or.inr rfl, h⟩)
  let T : Finset ℕ := {274177, 67280421310721, r}
  have sub : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hsize : T.card = 3 := by rcases hr with rfl | rfl <;> decide
  have hsmall : (∏ z ∈ T, (1 + 5 / (z : ℚ))) ≤ 2501 / 2500 := by
    rcases hr with rfl | rfl <;> norm_num [T, Finset.prod_insert]
  have := card_lt_of_product_gap sub hsmall hlarge
  omega

end KernelCount

open Finset

namespace ThirdPrimeExponents

private theorem residue_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq))

private theorem certified_1123178753 : Nat.Prime 1123178753 := by
  refine lucas_primality 1123178753 (3 : ZMod 1123178753) ?_ (fun q hq hd => ?_)
  · rw [show 1123178753 - 1 = 1123178752 by norm_num]
    reduce_mod_char
  · have factors : 1123178753 - 1 = [2 ^ 8, 59 ^ 1, 74363 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (1123178753 - 1) / 2 = 561589376 by norm_num]
      have val : (3 : ZMod 1123178753) ^ 561589376 = (1123178752 : ZMod 1123178753) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (1123178753 - 1) / 59 = 19036928 by norm_num]
      have val : (3 : ZMod 1123178753) ^ 19036928 = (79094208 : ZMod 1123178753) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (1123178753 - 1) / 74363 = 15104 by norm_num]
      have val : (3 : ZMod 1123178753) ^ 15104 = (217008531 : ZMod 1123178753) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_25591529 : Nat.Prime 25591529 := by
  refine lucas_primality 25591529 (3 : ZMod 25591529) ?_ (fun q hq hd => ?_)
  · rw [show 25591529 - 1 = 25591528 by norm_num]
    reduce_mod_char
  · have factors : 25591529 - 1 = [2 ^ 3, 17 ^ 2, 11069 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (25591529 - 1) / 2 = 12795764 by norm_num]
      have val : (3 : ZMod 25591529) ^ 12795764 = (25591528 : ZMod 25591529) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (25591529 - 1) / 17 = 1505384 by norm_num]
      have val : (3 : ZMod 25591529) ^ 1505384 = (14824227 : ZMod 25591529) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (25591529 - 1) / 11069 = 2312 by norm_num]
      have val : (3 : ZMod 25591529) ^ 2312 = (6307790 : ZMod 25591529) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_51183059 : Nat.Prime 51183059 := by
  refine lucas_primality 51183059 (2 : ZMod 51183059) ?_ (fun q hq hd => ?_)
  · rw [show 51183059 - 1 = 51183058 by norm_num]
    reduce_mod_char
  · have factors : 51183059 - 1 = [2 ^ 1, 25591529 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (51183059 - 1) / 2 = 25591529 by norm_num]
      have val : (2 : ZMod 51183059) ^ 25591529 = (51183058 : ZMod 51183059) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq certified_25591529).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (51183059 - 1) / 25591529 = 2 by norm_num]
      have val : (2 : ZMod 51183059) ^ 2 = (4 : ZMod 51183059) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_4094644721 : Nat.Prime 4094644721 := by
  refine lucas_primality 4094644721 (3 : ZMod 4094644721) ?_ (fun q hq hd => ?_)
  · rw [show 4094644721 - 1 = 4094644720 by norm_num]
    reduce_mod_char
  · have factors : 4094644721 - 1 = [2 ^ 4, 5 ^ 1, 51183059 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (4094644721 - 1) / 2 = 2047322360 by norm_num]
      have val : (3 : ZMod 4094644721) ^ 2047322360 = (4094644720 : ZMod 4094644721) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (4094644721 - 1) / 5 = 818928944 by norm_num]
      have val : (3 : ZMod 4094644721) ^ 818928944 = (856532698 : ZMod 4094644721) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq certified_51183059).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (4094644721 - 1) / 51183059 = 80 by norm_num]
      have val : (3 : ZMod 4094644721) ^ 80 = (2971473086 : ZMod 4094644721) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_326725283 : Nat.Prime 326725283 := by
  refine lucas_primality 326725283 (2 : ZMod 326725283) ?_ (fun q hq hd => ?_)
  · rw [show 326725283 - 1 = 326725282 by norm_num]
    reduce_mod_char
  · have factors : 326725283 - 1 = [2 ^ 1, 13 ^ 1, 2039 ^ 1, 6163 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (326725283 - 1) / 2 = 163362641 by norm_num]
      have val : (2 : ZMod 326725283) ^ 163362641 = (326725282 : ZMod 326725283) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (326725283 - 1) / 13 = 25132714 by norm_num]
      have val : (2 : ZMod 326725283) ^ 25132714 = (210809552 : ZMod 326725283) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (326725283 - 1) / 2039 = 160238 by norm_num]
      have val : (2 : ZMod 326725283) ^ 160238 = (182359050 : ZMod 326725283) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (326725283 - 1) / 6163 = 53014 by norm_num]
      have val : (2 : ZMod 326725283) ^ 53014 = (310989655 : ZMod 326725283) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_167283344897 : Nat.Prime 167283344897 := by
  refine lucas_primality 167283344897 (3 : ZMod 167283344897) ?_ (fun q hq hd => ?_)
  · rw [show 167283344897 - 1 = 167283344896 by norm_num]
    reduce_mod_char
  · have factors : 167283344897 - 1 = [2 ^ 9, 326725283 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (167283344897 - 1) / 2 = 83641672448 by norm_num]
      have val : (3 : ZMod 167283344897) ^ 83641672448 = (167283344896 : ZMod 167283344897) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq certified_326725283).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (167283344897 - 1) / 326725283 = 512 by norm_num]
      have val : (3 : ZMod 167283344897) ^ 512 = (98646327387 : ZMod 167283344897) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_63357646328033 : Nat.Prime 63357646328033 := by
  refine lucas_primality 63357646328033 (3 : ZMod 63357646328033) ?_ (fun q hq hd => ?_)
  · rw [show 63357646328033 - 1 = 63357646328032 by norm_num]
    reduce_mod_char
  · have factors : 63357646328033 - 1 = [2 ^ 5, 7 ^ 2, 47 ^ 1, 107 ^ 1, 367 ^ 1, 21893 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (63357646328033 - 1) / 2 = 31678823164016 by norm_num]
      have val : (3 : ZMod 63357646328033) ^ 31678823164016 = (63357646328032 : ZMod 63357646328033) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (63357646328033 - 1) / 7 = 9051092332576 by norm_num]
      have val : (3 : ZMod 63357646328033) ^ 9051092332576 = (33539996207775 : ZMod 63357646328033) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (63357646328033 - 1) / 47 = 1348035028256 by norm_num]
      have val : (3 : ZMod 63357646328033) ^ 1348035028256 = (36577412507486 : ZMod 63357646328033) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (63357646328033 - 1) / 107 = 592127535776 by norm_num]
      have val : (3 : ZMod 63357646328033) ^ 592127535776 = (48838693281264 : ZMod 63357646328033) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (63357646328033 - 1) / 367 = 172636638496 by norm_num]
      have val : (3 : ZMod 63357646328033) ^ 172636638496 = (55602122992698 : ZMod 63357646328033) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (63357646328033 - 1) / 21893 = 2893968224 by norm_num]
      have val : (3 : ZMod 63357646328033) ^ 2893968224 = (34979765877735 : ZMod 63357646328033) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem certified_829064278924378859847732500231750120396084746543915803841 : Nat.Prime 829064278924378859847732500231750120396084746543915803841 := by
  refine lucas_primality 829064278924378859847732500231750120396084746543915803841 (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ?_ (fun q hq hd => ?_)
  · rw [show 829064278924378859847732500231750120396084746543915803841 - 1 = 829064278924378859847732500231750120396084746543915803840 by norm_num]
    reduce_mod_char
  · have factors : 829064278924378859847732500231750120396084746543915803841 - 1 = [2 ^ 6, 3 ^ 1, 5 ^ 1, 13 ^ 1, 17 ^ 1, 29 ^ 1, 41 ^ 1, 73 ^ 1, 113 ^ 1, 149 ^ 1, 157 ^ 1, 601 ^ 1, 653 ^ 1, 4094644721 ^ 1, 167283344897 ^ 1, 63357646328033 ^ 1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨t, ht, htq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 2 = 414532139462189429923866250115875060198042373271957901920 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 414532139462189429923866250115875060198042373271957901920 = (829064278924378859847732500231750120396084746543915803840 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 3 = 276354759641459619949244166743916706798694915514638601280 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 276354759641459619949244166743916706798694915514638601280 = (282636468711852903956224208018840556734983146384332187296 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 5 = 165812855784875771969546500046350024079216949308783160768 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 165812855784875771969546500046350024079216949308783160768 = (691539802802262605804361762719086007474907657148773555821 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 13 = 63774175301875296911364038479365393876621903580301215680 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 63774175301875296911364038479365393876621903580301215680 = (301139030750579663484966299369051078369310545103638723823 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 17 = 48768486995551697638101911778338242376240279208465635520 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 48768486995551697638101911778338242376240279208465635520 = (103519387847444870682574760532001759312083019878296168272 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 29 = 28588423411185477925783879318336211048140853329100544960 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 28588423411185477925783879318336211048140853329100544960 = (513760204049221478124220713322434089654366399721915182477 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 41 = 20221079973765338045066646347115856595026457232778434240 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 20221079973765338045066646347115856595026457232778434240 = (424444151346615922913582541618612593265291195133825593825 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 73 = 11357044916772313148599075345640412608165544473204326080 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 11357044916772313148599075345640412608165544473204326080 = (477305733162484792619062110613130170458678218315052165324 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 113 = 7336852025879458936705597347183629384036148199503679680 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 7336852025879458936705597347183629384036148199503679680 = (464482069198361010972019464837992952150263560125094790852 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 149 = 5564189791438784294280083894172819599973723131167220160 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 5564189791438784294280083894172819599973723131167220160 = (152925253105252951998134172817920500660676880724915474848 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 157 = 5280664196970565986291289810393312868764870997095005120 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 5280664196970565986291289810393312868764870997095005120 = (229803331443017607783561137744970378881553317594872117647 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 601 = 1379474673751046355819854409703411182023435518375899840 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 1379474673751046355819854409703411182023435518375899840 = (667592300124758845679243556803586709933230766657549022957 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 653 = 1269623704325235619981213629757657152214524879852857280 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 1269623704325235619981213629757657152214524879852857280 = (542110454199336014589061351793493725244749244895611352959 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq certified_4094644721).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 4094644721 = 202475265966885545537842646991338353136715215040 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 202475265966885545537842646991338353136715215040 = (806434467197210436861676818526377626870003958573129306959 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq certified_167283344897).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 167283344897 = 4956047952262383316945019134314220529428374720 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 4956047952262383316945019134314220529428374720 = (207161422552026531169654235969825415006244424417759708782 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq certified_63357646328033).mp (hq.dvd_of_dvd_pow htq)
      subst q
      rw [show (829064278924378859847732500231750120396084746543915803841 - 1) / 63357646328033 = 13085465243325398164003317994157322524556480 by norm_num]
      have val : (7 : ZMod 829064278924378859847732500231750120396084746543915803841) ^ 13085465243325398164003317994157322524556480 = (675435049655759799999504577262132939432449261389073722740 : ZMod 829064278924378859847732500231750120396084746543915803841) := by reduce_mod_char
      rw [val]
      exact residue_ne_one (by decide)

private theorem component {n p q : ℕ} (hn : n ≠ 0)
    (balance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (prime : p.Prime) (present : p ∣ n) (qp : q.Prime) (odd : ¬ q ∣ 2)
    (factor : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have member := Nat.mem_primeFactors.mpr ⟨prime, present, hn⟩
  have prod := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) member
  rw [balance, add_comm] at prod
  exact (qp.dvd_mul.mp (factor.trans prod)).resolve_left odd

private theorem force_double {n z q d : ℕ} (hn : n ≠ 0)
    (balance : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2*n)
    (prime : z.Prime) (present : z ∣ n) (qp : q.Prime) (odd : ¬ q ∣ 2)
    (absent : ¬q ∣ n) (factor : q ∣ z^d + 1)
    (previous : d ∣ n.factorization z) : 2*d ∣ n.factorization z := by
  obtain ⟨k, hk⟩ := previous
  by_cases even : 2 ∣ k
  · obtain ⟨u, hu⟩ := even
    exact ⟨u, by rw [hk, hu]; ring⟩
  · have oddK : Odd k := by exact Nat.odd_iff.mpr (by omega)
    have mult := oddK.nat_add_dvd_pow_add_pow (z^d) 1
    simp only [one_pow] at mult
    exact False.elim (absent (component hn balance prime present qp odd
      (by rw [hk, pow_mul]; exact factor.trans mult)))

private theorem forbidden {n z : ℕ}
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ))
    (prime : z.Prime) (low : z < 1899)
    (outside : z ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) : ¬z ∣ n :=
  fun member => outside (small z prime member low)

private theorem chain_forbidden {n p q t : ℕ} (hn : n ≠ 0)
    (balance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (repeats : ∀ z, z.Prime → z ≠ 2 → z ^ 2 ∣ n →
      z ∈ ({p,274177,67280421310721} : Finset ℕ))
    (hp : q.Prime) (odd : q ≠ 2)
    (outside : q ∉ ({p,274177,67280421310721} : Finset ℕ))
    (tp : t.Prime) (tOdd : ¬ t ∣ 2) (absent : ¬ t ∣ n)
    (next : t ∣ q+1) : ¬q ∣ n := by
  intro hq
  have pos := hp.factorization_pos_of_dvd hn hq
  have below : ¬ 2 ≤ n.factorization q :=
    fun h => outside (repeats _ hp odd ((hp.pow_dvd_iff_le_factorization hn).mpr h))
  have exponent : n.factorization q = 1 := by omega
  exact absent (component hn balance hp hq tp tOdd (by rwa [exponent, pow_one]))

theorem divisible_3331 {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ))
    (repeats : ∀ z, z.Prime → z ≠ 2 → z ^ 2 ∣ n →
      z ∈ ({3331,274177,67280421310721} : Finset ℕ))
    (present : 3331 ∣ n) : 64 ∣ n.factorization 3331 := by
  have h0 : 1 ∣ n.factorization 3331 := one_dvd _
  have no17 : ¬ 17 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h1 : 2 ∣ n.factorization 3331 := force_double (d := 1) hn balance
    (by norm_num) present (by norm_num) (by decide) no17 (by decide) h0
  have no73 : ¬ 73 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h2 : 4 ∣ n.factorization 3331 := force_double (d := 2) hn balance
    (by norm_num) present (by norm_num) (by decide) no73 (by decide) h1
  have no97 : ¬ 97 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h3 : 8 ∣ n.factorization 3331 := force_double (d := 4) hn balance
    (by norm_num) present (by norm_num) (by decide) no97 (by decide) h2
  have no193 : ¬ 193 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h4 : 16 ∣ n.factorization 3331 := force_double (d := 8) hn balance
    (by norm_num) present (by norm_num) (by decide) no193 (by decide) h3
  have no967 : ¬ 967 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no13537 : ¬ 13537 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no967 (by decide)
  have h5 : 32 ∣ n.factorization 3331 := force_double (d := 16) hn balance
    (by norm_num) present (by norm_num) (by decide) no13537 (by decide) h4
  have no449 : ¬ 449 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h6 : 64 ∣ n.factorization 3331 := force_double (d := 32) hn balance
    (by norm_num) present (by norm_num) (by decide) no449 (by decide) h5
  exact h6

theorem divisible_3391 {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ))
    (repeats : ∀ z, z.Prime → z ≠ 2 → z ^ 2 ∣ n →
      z ∈ ({3391,274177,67280421310721} : Finset ℕ))
    (present : 3391 ∣ n) : 256 ∣ n.factorization 3391 := by
  have h0 : 1 ∣ n.factorization 3391 := one_dvd _
  have no53 : ¬ 53 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h1 : 2 ∣ n.factorization 3391 := force_double (d := 1) hn balance
    (by norm_num) present (by norm_num) (by decide) no53 (by decide) h0
  have no43 : ¬ 43 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no2874721 : ¬ 2874721 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no43 (by decide)
  have no5749441 : ¬ 5749441 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no2874721 (by decide)
  have h2 : 4 ∣ n.factorization 3391 := force_double (d := 2) hn balance
    (by norm_num) present (by norm_num) (by decide) no5749441 (by decide) h1
  have no17 : ¬ 17 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h3 : 8 ∣ n.factorization 3391 := force_double (d := 4) hn balance
    (by norm_num) present (by norm_num) (by decide) no17 (by decide) h2
  have no577 : ¬ 577 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h4 : 16 ∣ n.factorization 3391 := force_double (d := 8) hn balance
    (by norm_num) present (by norm_num) (by decide) no577 (by decide) h3
  have no347 : ¬ 347 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no2081 : ¬ 2081 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no347 (by decide)
  have h5 : 32 ∣ n.factorization 3391 := force_double (d := 16) hn balance
    (by norm_num) present (by norm_num) (by decide) no2081 (by decide) h4
  have no29 : ¬ 29 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no8641 : ¬ 8641 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no29 (by decide)
  have h6 : 64 ∣ n.factorization 3391 := force_double (d := 32) hn balance
    (by norm_num) present (by norm_num) (by decide) no8641 (by decide) h5
  have no257 : ¬ 257 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h7 : 128 ∣ n.factorization 3391 := force_double (d := 64) hn balance
    (by norm_num) present (by norm_num) (by decide) no257 (by decide) h6
  have no1069 : ¬ 1069 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no2137 : ¬ 2137 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no1069 (by decide)
  have no4273 : ¬ 4273 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no2137 (by decide)
  have no358931 : ¬ 358931 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no4273 (by decide)
  have no19382273 : ¬ 19382273 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no358931 (by decide)
  have h8 : 256 ∣ n.factorization 3391 := force_double (d := 128) hn balance
    (by norm_num) present (by norm_num) (by decide) no19382273 (by decide) h7
  exact h8

theorem divisible_3709 {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ))
    (repeats : ∀ z, z.Prime → z ≠ 2 → z ^ 2 ∣ n →
      z ∈ ({3709,274177,67280421310721} : Finset ℕ))
    (present : 3709 ∣ n) : 128 ∣ n.factorization 3709 := by
  have h0 : 1 ∣ n.factorization 3709 := one_dvd _
  have no53 : ¬ 53 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h1 : 2 ∣ n.factorization 3709 := force_double (d := 1) hn balance
    (by norm_num) present (by norm_num) (by decide) no53 (by decide) h0
  have no73 : ¬ 73 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no5839 : ¬ 5839 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no73 (by decide)
  have no6878341 : ¬ 6878341 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no5839 (by decide)
  have h2 : 4 ∣ n.factorization 3709 := force_double (d := 2) hn balance
    (by norm_num) present (by norm_num) (by decide) no6878341 (by decide) h1
  have no137 : ¬ 137 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h3 : 8 ∣ n.factorization 3709 := force_double (d := 4) hn balance
    (by norm_num) present (by norm_num) (by decide) no137 (by decide) h2
  have no17 : ¬ 17 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h4 : 16 ∣ n.factorization 3709 := force_double (d := 8) hn balance
    (by norm_num) present (by norm_num) (by decide) no17 (by decide) h3
  have no193 : ¬ 193 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h5 : 32 ∣ n.factorization 3709 := force_double (d := 16) hn balance
    (by norm_num) present (by norm_num) (by decide) no193 (by decide) h4
  have no257 : ¬ 257 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h6 : 64 ∣ n.factorization 3709 := force_double (d := 32) hn balance
    (by norm_num) present (by norm_num) (by decide) no257 (by decide) h5
  have no67 : ¬ 67 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no1123178753 : ¬ 1123178753 ∣ n := chain_forbidden hn balance repeats
    certified_1123178753 (by decide) (by decide) (by norm_num) (by decide) no67 (by decide)
  have h7 : 128 ∣ n.factorization 3709 := force_double (d := 64) hn balance
    (by norm_num) present certified_1123178753 (by decide) no1123178753 (by decide) h6
  exact h7

theorem divisible_3769 {n : ℕ} (hn : n ≠ 0)
    (balance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ))
    (repeats : ∀ z, z.Prime → z ≠ 2 → z ^ 2 ∣ n →
      z ∈ ({3769,274177,67280421310721} : Finset ℕ))
    (present : 3769 ∣ n) : 256 ∣ n.factorization 3769 := by
  have h0 : 1 ∣ n.factorization 3769 := one_dvd _
  have no13 : ¬ 13 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h1 : 2 ∣ n.factorization 3769 := force_double (d := 1) hn balance
    (by norm_num) present (by norm_num) (by decide) no13 (by decide) h0
  have no73 : ¬ 73 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h2 : 4 ∣ n.factorization 3769 := force_double (d := 2) hn balance
    (by norm_num) present (by norm_num) (by decide) no73 (by decide) h1
  have no41 : ¬ 41 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h3 : 8 ∣ n.factorization 3769 := force_double (d := 4) hn balance
    (by norm_num) present (by norm_num) (by decide) no41 (by decide) h2
  have no17 : ¬ 17 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h4 : 16 ∣ n.factorization 3769 := force_double (d := 8) hn balance
    (by norm_num) present (by norm_num) (by decide) no17 (by decide) h3
  have no37 : ¬ 37 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have noLarge : ¬ 829064278924378859847732500231750120396084746543915803841 ∣ n := chain_forbidden hn balance repeats
    certified_829064278924378859847732500231750120396084746543915803841 (by decide) (by decide) (by norm_num) (by decide) no37 (by decide)
  have h5 : 32 ∣ n.factorization 3769 := force_double (d := 16) hn balance
    (by norm_num) present certified_829064278924378859847732500231750120396084746543915803841 (by decide) noLarge (by decide) h4
  have no641 : ¬ 641 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h6 : 64 ∣ n.factorization 3769 := force_double (d := 32) hn balance
    (by norm_num) present (by norm_num) (by decide) no641 (by decide) h5
  have no587 : ¬ 587 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have no2347 : ¬ 2347 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no587 (by decide)
  have no14081 : ¬ 14081 ∣ n := chain_forbidden hn balance repeats
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) no2347 (by decide)
  have h7 : 128 ∣ n.factorization 3769 := force_double (d := 64) hn balance
    (by norm_num) present (by norm_num) (by decide) no14081 (by decide) h6
  have no257 : ¬ 257 ∣ n := forbidden small (by norm_num) (by decide) (by decide)
  have h8 : 256 ∣ n.factorization 3769 := force_double (d := 128) hn balance
    (by norm_num) present (by norm_num) (by decide) no257 (by decide) h7
  exact h8

end ThirdPrimeExponents

theorem small_kernel_exponents {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) :
    ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ), S={p,274177,67280421310721} →
      (if p=3331 then 64 else if p=3709 then 128 else 256) ∣ n.factorization p := by
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have low (q : ℕ) (prime : q.Prime) (present : q ∣ n) (bound : q < 1899) :
      q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using small q prime present bound
  intro p survivor shape
  have repeats (z : ℕ) (prime : z.Prime) (odd : z ≠ 2) (square : z^2 ∣ n) :
      z ∈ ({p,274177,67280421310721} : Finset ℕ) :=
    shape ▸ (hS z).mpr ⟨prime, odd, square⟩
  have member : p ∈ S := by simp [shape]
  have present : p ∣ n :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp member).2.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at survivor
  rcases survivor with rfl | rfl | rfl | rfl
  · exact ThirdPrimeExponents.divisible_3331 hn.2.ne' balance low repeats present
  · exact ThirdPrimeExponents.divisible_3391 hn.2.ne' balance low repeats present
  · exact ThirdPrimeExponents.divisible_3709 hn.2.ne' balance low repeats present
  · exact ThirdPrimeExponents.divisible_3769 hn.2.ne' balance low repeats present

/- A forbidden small prime dividing Q^d+1 also forbids every odd multiple of
d as the multiplicity of the fixed Fermat prime Q. -/
theorem low_strip {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hQ : 67280421310721 ^ 2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    n.factorization 67280421310721 % 80 ≠ 40 ∧
    n.factorization 67280421310721 % 112 ≠ 56 ∧
    n.factorization 67280421310721 % 464 ≠ 232 := by
  have hprime := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2.prime_67280421310721
  have divides : 67280421310721 ∣ n := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hQ
  let e := n.factorization 67280421310721
  have exclude (q d : ℕ) (hp : q.Prime) (odd : ¬ q ∣ 2) (absent : ¬ q ∣ n)
      (powmod : (67280421310721 : ZMod q)^d+1 = 0) (res : e % (2*d) = d) : False := by
    have hd : q ∣ 67280421310721^d + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast
      exact powmod)
    have split := Nat.mod_add_div e (2*d)
    rw [res] at split
    have he : n.factorization 67280421310721 = d * (2*(e/(2*d))+1) := by
      change e = _
      calc e = d + (2*d)*(e/(2*d)) := split.symm
           _ = _ := by ring
    exact absent (FermatForcing.factor_hits_n hn hprime divides hp odd hd he ⟨_, rfl⟩)
  refine ⟨fun h => exclude 401 40 (by norm_num) (by decide) ?_ (by reduce_mod_char) h,
    fun h => exclude 113 56 (by norm_num) (by decide) ?_ (by reduce_mod_char) h,
    fun h => exclude 929 232 (by norm_num) (by decide) ?_ (by reduce_mod_char) h⟩ <;>
    intro hd
  · have cases := small 401 (by norm_num) hd (by decide)
    omega
  · have cases := small 113 (by norm_num) hd (by decide)
    omega
  · have cases := small 929 (by norm_num) hd (by decide)
    omega

private theorem repeat_mem {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hne : p ≠ 2) (h : 0 < n.factorization p ∧ Even (n.factorization p)) : p ∈ S := by
  have pp : p.Prime := by
    by_contra hnot
    exact h.1.ne' (Nat.factorization_eq_zero_of_not_prime n hnot)
  obtain ⟨k,hk⟩ := h.2
  have hpos := h.1
  exact (hS p).mpr ⟨pp, hne, (pp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    n.factorization 67280421310721 % 16384 = 8192 →
    3391489 ∈ S → Even (n.factorization 3391489) →
    ((31948801 ∈ S ∧ Even (n.factorization 31948801)) ∨
      (15974401 ∈ S ∧ Even (n.factorization 15974401))) →
    5 ≤ S.card →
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    ((n.factorization 67280421310721 % 1024 = 512 ∧ 109815809 ∈ S ∧
      Even (n.factorization 109815809)) ∨
      (n.factorization 67280421310721 % 4096 = 2048 ∧ 925697 ∈ S ∧
        Even (n.factorization 925697))) →
    4 ≤ S.card →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    let e := n.factorization 67280421310721
    e % 16384 ≠ 8192 → e % 1024 ≠ 512 → e % 4096 ≠ 2048 →
    e % 80 ≠ 40 → e % 112 ≠ 56 → e % 464 ≠ 232 →
    (∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ), S = {p,274177,67280421310721} →
      (if p=3331 then 64 else if p=3709 then 128 else 256) ∣ n.factorization p) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A1, b1⟩ ⟨A2, b2⟩ ⟨A3, b3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hns S hS hz hupper h4 h3 h5 h7 h19 hext h16 h64 h31 small h223 h991 h1783 h48 hthick h2card h128 hP hQ heQ h3card hn3 cond5 cond7 cond13 cond17
  have hQd : 67280421310721 ∣ n := (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hQ
  have pMem : 274177 ∈ S := (hS _).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2.prime_274177, by decide, hP⟩
  have qMem : 67280421310721 ∈ S := (hS _).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2.prime_67280421310721, by decide, hQ⟩
  have excluded (q : ℕ) (hq : q.Prime) (hlt : q < 1899)
      (hno : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)) :
      ¬ q ∣ n := fun hd => hno (small q hq hd hlt)
  have mark {p : ℕ} := @repeat_mem n p S hn.2.ne' hS
  by_cases high : n.factorization 67280421310721 % 16384 = 8192
  · obtain ⟨r, choices⟩ := FermatForcing.force8192 hn hQd
      (excluded 229 (by norm_num) (by decide) (by decide))
      (excluded 131 (by norm_num) (by decide) (by decide)) high
    have rMem := mark (by decide : 3391489 ≠ 2) r
    have alt : (31948801 ∈ S ∧ Even (n.factorization 31948801)) ∨
        (15974401 ∈ S ∧ Even (n.factorization 15974401)) :=
      choices.imp (fun h => ⟨mark (by decide) h, h.2⟩) (fun h => ⟨mark (by decide) h, h.2⟩)
    have card := KernelCount.five_repeats pMem qMem rMem (alt.imp And.left And.left) hthick
    exact (b1 n hn hns S hS hz hupper h4 h3 h5 h7 h19 hext h16 h64 h31 small h223 h991 h1783 h48 hthick h2card h128 hP hQ heQ h3card hn3 cond5 cond7 cond13 cond17
      high rMem r.2 alt card).trans (le_max_left ..)
  have midBound := b2 n hn hns S hS hz hupper h4 h3 h5 h7 h19 hext h16 h64 h31 small h223 h991 h1783 h48 hthick h2card h128 hP hQ heQ h3card hn3 cond5 cond7 cond13 cond17
  have midLe : A2 ≤ max A1 (max A2 A3) := (le_max_left ..).trans (le_max_right ..)
  by_cases mid : n.factorization 67280421310721 % 1024 = 512
  · have h := FermatForcing.force512 hn hQd (excluded 13 (by norm_num) (by decide) (by decide)) mid
    have mem := mark (by decide : 109815809 ≠ 2) h
    have card := KernelCount.four_repeats pMem qMem (Or.inl mem) hthick
    exact (midBound (Or.inl ⟨mid, mem, h.2⟩) card).trans midLe
  by_cases upper : n.factorization 67280421310721 % 4096 = 2048
  · have h := FermatForcing.force2048 hn hQd (excluded 41 (by norm_num) (by decide) (by decide)) upper
    have mem := mark (by decide : 925697 ≠ 2) h
    have card := KernelCount.four_repeats pMem qMem (Or.inr mem) hthick
    exact (midBound (Or.inr ⟨upper, mem, h.2⟩) card).trans midLe
  obtain ⟨lo1,lo2,lo3⟩ := low_strip hn hQ small
  exact (b3 n hn hns S hS hz hupper h4 h3 h5 h7 h19 hext h16 h64 h31 small h223 h991 h1783 h48 hthick h2card h128 hP hQ heQ h3card hn3 cond5 cond7 cond13 cond17
    high mid upper lo1 lo2 lo3 (small_kernel_exponents hn hS small)).trans
      ((le_max_right ..).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R2
