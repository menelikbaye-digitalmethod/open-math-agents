import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1

-- Advance the eleventh-power binary exponent ladder from 2^33 to 2^40 by eliminating
-- levels 36 and 38 via prime-forest collisions from explicit Fermat factors.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 40 ≠ 2 ^ 39

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (padicValNat 2 n % 2 ^ 34 = 2 ^ 33 ∨
     padicValNat 2 n % 2 ^ 35 = 2 ^ 34 ∨
     padicValNat 2 n % 2 ^ 36 = 2 ^ 35 ∨
     padicValNat 2 n % 2 ^ 38 = 2 ^ 37) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    2 ^ 40 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem cert_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 (3 : ZMod 2748779069441) ?_ (fun q hq hd => ?_)
  · rw [show 2748779069441 - 1 = 2748779069440 from by norm_num]
    reduce_mod_char
  · have e : 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2748779069441 - 1) / 2 = 1374389534720 from by norm_num]
      have h2 : (3 : ZMod 2748779069441) ^ 1374389534720 = ((2748779069440 : ℕ) : ZMod 2748779069441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2748779069441 - 1) / 5 = 549755813888 from by norm_num]
      have h2 : (3 : ZMod 2748779069441) ^ 549755813888 = ((319891390327 : ℕ) : ZMod 2748779069441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem cert_6597069766657 : Nat.Prime 6597069766657 := by
  refine lucas_primality 6597069766657 (5 : ZMod 6597069766657) ?_ (fun q hq hd => ?_)
  · rw [show 6597069766657 - 1 = 6597069766656 from by norm_num]
    reduce_mod_char
  · have e : 6597069766657 - 1 = [2 ^ 41, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6597069766657 - 1) / 2 = 3298534883328 from by norm_num]
      have h2 : (5 : ZMod 6597069766657) ^ 3298534883328 = ((6597069766656 : ℕ) : ZMod 6597069766657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6597069766657 - 1) / 3 = 2199023255552 from by norm_num]
      have h2 : (5 : ZMod 6597069766657) ^ 2199023255552 = ((2000779854491 : ℕ) : ZMod 6597069766657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem dvd_F36 : 2748779069441 ∣ 2 ^ 2 ^ 36 + 1 := by
  apply dvd_two_pow_two_pow_add_one (by norm_num)
  have s0 : (2 : ZMod 2748779069441) ^ 2 ^ 0 = ((2 : ℕ) : ZMod 2748779069441) := by norm_num
  have s1 : (2 : ZMod 2748779069441) ^ 2 ^ 1 = ((4 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s0]
    exact zmod_sq_step (by norm_num)
  have s2 : (2 : ZMod 2748779069441) ^ 2 ^ 2 = ((16 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s1]
    exact zmod_sq_step (by norm_num)
  have s3 : (2 : ZMod 2748779069441) ^ 2 ^ 3 = ((256 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s2]
    exact zmod_sq_step (by norm_num)
  have s4 : (2 : ZMod 2748779069441) ^ 2 ^ 4 = ((65536 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s3]
    exact zmod_sq_step (by norm_num)
  have s5 : (2 : ZMod 2748779069441) ^ 2 ^ 5 = ((4294967296 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s4]
    exact zmod_sq_step (by norm_num)
  have s6 : (2 : ZMod 2748779069441) ^ 2 ^ 6 = ((1099504916890 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s5]
    exact zmod_sq_step (by norm_num)
  have s7 : (2 : ZMod 2748779069441) ^ 2 ^ 7 = ((2264993953203 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s6]
    exact zmod_sq_step (by norm_num)
  have s8 : (2 : ZMod 2748779069441) ^ 2 ^ 8 = ((2120913949784 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s7]
    exact zmod_sq_step (by norm_num)
  have s9 : (2 : ZMod 2748779069441) ^ 2 ^ 9 = ((710171560139 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s8]
    exact zmod_sq_step (by norm_num)
  have s10 : (2 : ZMod 2748779069441) ^ 2 ^ 10 = ((883196407463 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s9]
    exact zmod_sq_step (by norm_num)
  have s11 : (2 : ZMod 2748779069441) ^ 2 ^ 11 = ((2114181686399 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s10]
    exact zmod_sq_step (by norm_num)
  have s12 : (2 : ZMod 2748779069441) ^ 2 ^ 12 = ((1913320623323 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s11]
    exact zmod_sq_step (by norm_num)
  have s13 : (2 : ZMod 2748779069441) ^ 2 ^ 13 = ((1267793709804 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s12]
    exact zmod_sq_step (by norm_num)
  have s14 : (2 : ZMod 2748779069441) ^ 2 ^ 14 = ((2181112594828 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s13]
    exact zmod_sq_step (by norm_num)
  have s15 : (2 : ZMod 2748779069441) ^ 2 ^ 15 = ((2092876171257 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s14]
    exact zmod_sq_step (by norm_num)
  have s16 : (2 : ZMod 2748779069441) ^ 2 ^ 16 = ((1139195377724 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s15]
    exact zmod_sq_step (by norm_num)
  have s17 : (2 : ZMod 2748779069441) ^ 2 ^ 17 = ((2153720265642 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s16]
    exact zmod_sq_step (by norm_num)
  have s18 : (2 : ZMod 2748779069441) ^ 2 ^ 18 = ((2637354718716 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s17]
    exact zmod_sq_step (by norm_num)
  have s19 : (2 : ZMod 2748779069441) ^ 2 ^ 19 = ((416372975494 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s18]
    exact zmod_sq_step (by norm_num)
  have s20 : (2 : ZMod 2748779069441) ^ 2 ^ 20 = ((2209705620503 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s19]
    exact zmod_sq_step (by norm_num)
  have s21 : (2 : ZMod 2748779069441) ^ 2 ^ 21 = ((977420345168 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s20]
    exact zmod_sq_step (by norm_num)
  have s22 : (2 : ZMod 2748779069441) ^ 2 ^ 22 = ((49412026618 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s21]
    exact zmod_sq_step (by norm_num)
  have s23 : (2 : ZMod 2748779069441) ^ 2 ^ 23 = ((799756477240 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s22]
    exact zmod_sq_step (by norm_num)
  have s24 : (2 : ZMod 2748779069441) ^ 2 ^ 24 = ((2266424493275 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s23]
    exact zmod_sq_step (by norm_num)
  have s25 : (2 : ZMod 2748779069441) ^ 2 ^ 25 = ((1999089509029 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s24]
    exact zmod_sq_step (by norm_num)
  have s26 : (2 : ZMod 2748779069441) ^ 2 ^ 26 = ((2001923087402 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s25]
    exact zmod_sq_step (by norm_num)
  have s27 : (2 : ZMod 2748779069441) ^ 2 ^ 27 = ((673853936382 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s26]
    exact zmod_sq_step (by norm_num)
  have s28 : (2 : ZMod 2748779069441) ^ 2 ^ 28 = ((2500909805798 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s27]
    exact zmod_sq_step (by norm_num)
  have s29 : (2 : ZMod 2748779069441) ^ 2 ^ 29 = ((2184254898775 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s28]
    exact zmod_sq_step (by norm_num)
  have s30 : (2 : ZMod 2748779069441) ^ 2 ^ 30 = ((1095609302243 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s29]
    exact zmod_sq_step (by norm_num)
  have s31 : (2 : ZMod 2748779069441) ^ 2 ^ 31 = ((1542606164399 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s30]
    exact zmod_sq_step (by norm_num)
  have s32 : (2 : ZMod 2748779069441) ^ 2 ^ 32 = ((2109993363341 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s31]
    exact zmod_sq_step (by norm_num)
  have s33 : (2 : ZMod 2748779069441) ^ 2 ^ 33 = ((752293713859 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s32]
    exact zmod_sq_step (by norm_num)
  have s34 : (2 : ZMod 2748779069441) ^ 2 ^ 34 = ((1689967404836 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s33]
    exact zmod_sq_step (by norm_num)
  have s35 : (2 : ZMod 2748779069441) ^ 2 ^ 35 = ((674676058031 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s34]
    exact zmod_sq_step (by norm_num)
  have s36 : (2 : ZMod 2748779069441) ^ 2 ^ 36 = ((2748779069440 : ℕ) : ZMod 2748779069441) := by
    rw [pow_succ, pow_mul, s35]
    exact zmod_sq_step (by norm_num)
  exact s36

theorem dvd_F38 : 6597069766657 ∣ 2 ^ 2 ^ 38 + 1 := by
  apply dvd_two_pow_two_pow_add_one (by norm_num)
  have s0 : (2 : ZMod 6597069766657) ^ 2 ^ 0 = ((2 : ℕ) : ZMod 6597069766657) := by norm_num
  have s1 : (2 : ZMod 6597069766657) ^ 2 ^ 1 = ((4 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s0]
    exact zmod_sq_step (by norm_num)
  have s2 : (2 : ZMod 6597069766657) ^ 2 ^ 2 = ((16 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s1]
    exact zmod_sq_step (by norm_num)
  have s3 : (2 : ZMod 6597069766657) ^ 2 ^ 3 = ((256 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s2]
    exact zmod_sq_step (by norm_num)
  have s4 : (2 : ZMod 6597069766657) ^ 2 ^ 4 = ((65536 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s3]
    exact zmod_sq_step (by norm_num)
  have s5 : (2 : ZMod 6597069766657) ^ 2 ^ 5 = ((4294967296 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s4]
    exact zmod_sq_step (by norm_num)
  have s6 : (2 : ZMod 6597069766657) ^ 2 ^ 6 = ((4398043714902 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s5]
    exact zmod_sq_step (by norm_num)
  have s7 : (2 : ZMod 6597069766657) ^ 2 ^ 7 = ((488671834566 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s6]
    exact zmod_sq_step (by norm_num)
  have s8 : (2 : ZMod 6597069766657) ^ 2 ^ 8 = ((3085872140509 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s7]
    exact zmod_sq_step (by norm_num)
  have s9 : (2 : ZMod 6597069766657) ^ 2 ^ 9 = ((4108376306879 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s8]
    exact zmod_sq_step (by norm_num)
  have s10 : (2 : ZMod 6597069766657) ^ 2 ^ 10 = ((2617568803279 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s9]
    exact zmod_sq_step (by norm_num)
  have s11 : (2 : ZMod 6597069766657) ^ 2 ^ 11 = ((1091003198322 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s10]
    exact zmod_sq_step (by norm_num)
  have s12 : (2 : ZMod 6597069766657) ^ 2 ^ 12 = ((6495426543309 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s11]
    exact zmod_sq_step (by norm_num)
  have s13 : (2 : ZMod 6597069766657) ^ 2 ^ 13 = ((3959659784585 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s12]
    exact zmod_sq_step (by norm_num)
  have s14 : (2 : ZMod 6597069766657) ^ 2 ^ 14 = ((3523841981434 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s13]
    exact zmod_sq_step (by norm_num)
  have s15 : (2 : ZMod 6597069766657) ^ 2 ^ 15 = ((496938976073 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s14]
    exact zmod_sq_step (by norm_num)
  have s16 : (2 : ZMod 6597069766657) ^ 2 ^ 16 = ((464259776611 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s15]
    exact zmod_sq_step (by norm_num)
  have s17 : (2 : ZMod 6597069766657) ^ 2 ^ 17 = ((6558353874412 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s16]
    exact zmod_sq_step (by norm_num)
  have s18 : (2 : ZMod 6597069766657) ^ 2 ^ 18 = ((4882407203484 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s17]
    exact zmod_sq_step (by norm_num)
  have s19 : (2 : ZMod 6597069766657) ^ 2 ^ 19 = ((2510014507392 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s18]
    exact zmod_sq_step (by norm_num)
  have s20 : (2 : ZMod 6597069766657) ^ 2 ^ 20 = ((5386321874671 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s19]
    exact zmod_sq_step (by norm_num)
  have s21 : (2 : ZMod 6597069766657) ^ 2 ^ 21 = ((3875150682443 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s20]
    exact zmod_sq_step (by norm_num)
  have s22 : (2 : ZMod 6597069766657) ^ 2 ^ 22 = ((3180992497930 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s21]
    exact zmod_sq_step (by norm_num)
  have s23 : (2 : ZMod 6597069766657) ^ 2 ^ 23 = ((5705782116927 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s22]
    exact zmod_sq_step (by norm_num)
  have s24 : (2 : ZMod 6597069766657) ^ 2 ^ 24 = ((1379222523227 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s23]
    exact zmod_sq_step (by norm_num)
  have s25 : (2 : ZMod 6597069766657) ^ 2 ^ 25 = ((539844369630 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s24]
    exact zmod_sq_step (by norm_num)
  have s26 : (2 : ZMod 6597069766657) ^ 2 ^ 26 = ((1033525561654 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s25]
    exact zmod_sq_step (by norm_num)
  have s27 : (2 : ZMod 6597069766657) ^ 2 ^ 27 = ((1442741986426 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s26]
    exact zmod_sq_step (by norm_num)
  have s28 : (2 : ZMod 6597069766657) ^ 2 ^ 28 = ((3963462771308 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s27]
    exact zmod_sq_step (by norm_num)
  have s29 : (2 : ZMod 6597069766657) ^ 2 ^ 29 = ((4073991931006 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s28]
    exact zmod_sq_step (by norm_num)
  have s30 : (2 : ZMod 6597069766657) ^ 2 ^ 30 = ((3572780448871 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s29]
    exact zmod_sq_step (by norm_num)
  have s31 : (2 : ZMod 6597069766657) ^ 2 ^ 31 = ((4764192189930 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s30]
    exact zmod_sq_step (by norm_num)
  have s32 : (2 : ZMod 6597069766657) ^ 2 ^ 32 = ((1419930261364 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s31]
    exact zmod_sq_step (by norm_num)
  have s33 : (2 : ZMod 6597069766657) ^ 2 ^ 33 = ((3629431144387 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s32]
    exact zmod_sq_step (by norm_num)
  have s34 : (2 : ZMod 6597069766657) ^ 2 ^ 34 = ((6055625058403 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s33]
    exact zmod_sq_step (by norm_num)
  have s35 : (2 : ZMod 6597069766657) ^ 2 ^ 35 = ((5157854745244 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s34]
    exact zmod_sq_step (by norm_num)
  have s36 : (2 : ZMod 6597069766657) ^ 2 ^ 36 = ((5625528666009 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s35]
    exact zmod_sq_step (by norm_num)
  have s37 : (2 : ZMod 6597069766657) ^ 2 ^ 37 = ((6588471482459 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s36]
    exact zmod_sq_step (by norm_num)
  have s38 : (2 : ZMod 6597069766657) ^ 2 ^ 38 = ((6597069766656 : ℕ) : ZMod 6597069766657) := by
    rw [pow_succ, pow_mul, s37]
    exact zmod_sq_step (by norm_num)
  exact s38

theorem k_fermat_36 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 2 ^ 36 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have gF : 2748779069441 ∈ P := S2 2748779069441 cert_2748779069441 (by norm_num) (hnz (by norm_num)) (dvd_F36.trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 2748779069441 gF (by norm_num) (by norm_num)) (by norm_num)

theorem k_fermat_38 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 2 ^ 38 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have gF : 6597069766657 ∈ P := S2 6597069766657 cert_6597069766657 (by norm_num) (hnz (by norm_num)) (dvd_F38.trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 83 g83 6597069766657 gF (by norm_num) (by norm_num)) (by norm_num)

theorem high_tail_40 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (h33 : m % 2 ^ 33 = 0)
    (ne39 : m % 2 ^ 40 ≠ 2 ^ 39) :
    (m % 2 ^ 34 = 2 ^ 33 ∨ m % 2 ^ 35 = 2 ^ 34 ∨ m % 2 ^ 36 = 2 ^ 35 ∨ m % 2 ^ 38 = 2 ^ 37) ∨
    2 ^ 40 ∣ m := by
  by_cases c33 : m % 2 ^ 34 = 2 ^ 33
  · exact Or.inl (Or.inl c33)
  have h34 : m % 2 ^ 34 = 0 := by
    simpa [show 2 * 2 ^ 33 = 2 ^ 34 from by norm_num] using dbl (k := 2 ^ 33) (by norm_num) h33 c33
  by_cases c34 : m % 2 ^ 35 = 2 ^ 34
  · exact Or.inl (Or.inr (Or.inl c34))
  have h35 : m % 2 ^ 35 = 0 := by
    simpa [show 2 * 2 ^ 34 = 2 ^ 35 from by norm_num] using dbl (k := 2 ^ 34) (by norm_num) h34 c34
  by_cases c35 : m % 2 ^ 36 = 2 ^ 35
  · exact Or.inl (Or.inr (Or.inr (Or.inl c35)))
  have h36 : m % 2 ^ 36 = 0 := by
    simpa [show 2 * 2 ^ 35 = 2 ^ 36 from by norm_num] using dbl (k := 2 ^ 35) (by norm_num) h35 c35
  have h37 : m % 2 ^ 37 = 0 := by
    have ne36 : m % (2 * 2 ^ 36) ≠ 2 ^ 36 := fun hm =>
      k_fermat_36 hP E (two_pow_add_one_dvd_of_odd_mul hm)
    simpa [show 2 * 2 ^ 36 = 2 ^ 37 from by norm_num] using dbl (k := 2 ^ 36) (by norm_num) h36 ne36
  by_cases c37 : m % 2 ^ 38 = 2 ^ 37
  · exact Or.inl (Or.inr (Or.inr (Or.inr c37)))
  have h38 : m % 2 ^ 38 = 0 := by
    simpa [show 2 * 2 ^ 37 = 2 ^ 38 from by norm_num] using dbl (k := 2 ^ 37) (by norm_num) h37 c37
  have h39 : m % 2 ^ 39 = 0 := by
    have ne38 : m % (2 * 2 ^ 38) ≠ 2 ^ 38 := fun hm =>
      k_fermat_38 hP E (two_pow_add_one_dvd_of_odd_mul hm)
    simpa [show 2 * 2 ^ 38 = 2 ^ 39 from by norm_num] using dbl (k := 2 ^ 38) (by norm_num) h38 ne38
  have h40 : m % 2 ^ 40 = 0 := by
    have ne39' : m % (2 * 2 ^ 39) ≠ 2 ^ 39 := by
      simpa [show 2 * 2 ^ 39 = 2 ^ 40 from by norm_num] using ne39
    simpa [show 2 * 2 ^ 39 = 2 ^ 40 from by norm_num] using dbl (k := 2 ^ 39) (by norm_num) h39 ne39'
  exact Or.inr (Nat.dvd_of_mod_eq_zero h40)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  rintro h1 ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A2 A3, fun n h hiff he hdvd33 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, ha] at E
  have h33' : padicValNat 2 n % 2 ^ 33 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdvd33)
  have ne39 : padicValNat 2 n % 2 ^ 40 ≠ 2 ^ 39 := h1 n h hiff he
  rcases high_tail_40 hP E h33' ne39 with c | c
  · exact (h2 n h hiff he c).trans (le_max_left _ _)
  · exact (h3 n h hiff he c).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R2
