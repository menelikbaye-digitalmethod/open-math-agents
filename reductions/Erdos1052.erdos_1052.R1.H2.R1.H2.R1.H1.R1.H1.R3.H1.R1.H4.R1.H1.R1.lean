import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H4.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1_H1_R1

open Finset Erdos1052H4Seeds Erdos1052H4Closure Erdos1052H4Cardinal
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

/-! Candidate factors come from the Cunningham Project's Table 2+(4k),
entries 496, 656, and 1168. The Lucas certificates below verify primality.
Each period lemma checks divisibility and the cofactor remainder directly.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt -/

private lemma prime3477431 : Nat.Prime 3477431 := by
  apply lucas_primality _ (11 : ZMod 3477431)
  · reduce_mod_char
  · intro q hq hd
    rw [show (3477431 : ℕ)-1=2*(5*(11*(101*(313)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 11)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 101)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 313)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime24063822521 : Nat.Prime 24063822521 := by
  apply lucas_primality _ (3 : ZMod 24063822521)
  · reduce_mod_char
  · intro q hq hd
    rw [show (24063822521 : ℕ)-1=2^3*(5*(173*(3477431))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 173)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime3477431 : Nat.Prime 3477431)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime5197785664537 : Nat.Prime 5197785664537 := by
  apply lucas_primality _ (13 : ZMod 5197785664537)
  · reduce_mod_char
  · intro q hq hd
    rw [show (5197785664537 : ℕ)-1=2^3*(3^3*(24063822521)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime24063822521 : Nat.Prime 24063822521)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime2016740837840357 : Nat.Prime 2016740837840357 := by
  apply lucas_primality _ (2 : ZMod 2016740837840357)
  · reduce_mod_char
  · intro q hq hd
    rw [show (2016740837840357 : ℕ)-1=2^2*(97*(5197785664537)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 97)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime5197785664537 : Nat.Prime 5197785664537)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime19301855478655894221313 : Nat.Prime 19301855478655894221313 := by
  apply lucas_primality _ (5 : ZMod 19301855478655894221313)
  · reduce_mod_char
  · intro q hq hd
    rw [show (19301855478655894221313 : ℕ)-1=2^9*(3^2*(31*(67*(2016740837840357)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 31)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 67)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime2016740837840357 : Nat.Prime 2016740837840357)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime25782919 : Nat.Prime 25782919 := by
  apply lucas_primality _ (3 : ZMod 25782919)
  · reduce_mod_char
  · intro q hq hd
    rw [show (25782919 : ℕ)-1=2*(3*(7^2*(87697))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 87697)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime567125497 : Nat.Prime 567125497 := by
  apply lucas_primality _ (5 : ZMod 567125497)
  · reduce_mod_char
  · intro q hq hd
    rw [show (567125497 : ℕ)-1=2^3*(3^3*(7*(375083))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 7)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 375083)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime32206359010364528536290817 : Nat.Prime 32206359010364528536290817 := by
  apply lucas_primality _ (5 : ZMod 32206359010364528536290817)
  · reduce_mod_char
  · intro q hq hd
    rw [show (32206359010364528536290817 : ℕ)-1=2^9*(3^2*(17*(31*(907*(25782919*(567125497)))))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 17)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 31)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 907)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime25782919 : Nat.Prime 25782919)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime567125497 : Nat.Prime 567125497)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime1137948235396559809 : Nat.Prime 1137948235396559809 := by
  apply lucas_primality _ (19 : ZMod 1137948235396559809)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1137948235396559809 : ℕ)-1=2^6*(3*(13*(73*(349*(86783*(206203)))))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 13)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 73)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 349)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 86783)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 206203)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime47402561 : Nat.Prime 47402561 := by
  apply lucas_primality _ (11 : ZMod 47402561)
  · reduce_mod_char
  · intro q hq hd
    rw [show (47402561 : ℕ)-1=2^6*(5*(41*(3613))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 41)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3613)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime92172833 : Nat.Prime 92172833 := by
  apply lucas_primality _ (3 : ZMod 92172833)
  · reduce_mod_char
  · intro q hq hd
    rw [show (92172833 : ℕ)-1=2^5*(941*(3061)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 941)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3061)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime553036999 : Nat.Prime 553036999 := by
  apply lucas_primality _ (3 : ZMod 553036999)
  · reduce_mod_char
  · intro q hq hd
    rw [show (553036999 : ℕ)-1=2*(3*(92172833)) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime92172833 : Nat.Prime 92172833)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime591100350038949953 : Nat.Prime 591100350038949953 := by
  apply lucas_primality _ (3 : ZMod 591100350038949953)
  · reduce_mod_char
  · intro q hq hd
    rw [show (591100350038949953 : ℕ)-1=2^6*(41*(71*(5737*(553036999)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 41)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 71)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5737)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime553036999 : Nat.Prime 553036999)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime13307461 : Nat.Prime 13307461 := by
  apply lucas_primality _ (6 : ZMod 13307461)
  · reduce_mod_char
  · intro q hq hd
    rw [show (13307461 : ℕ)-1=2^2*(3*(5*(257*(863)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 257)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 863)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime1776230230835549 : Nat.Prime 1776230230835549 := by
  apply lucas_primality _ (2 : ZMod 1776230230835549)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1776230230835549 : ℕ)-1=2^2*(23*(97*(14957*(13307461)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 23)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 97)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 14957)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime13307461 : Nat.Prime 13307461)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime1668576469005068046209 : Nat.Prime 1668576469005068046209 := by
  apply lucas_primality _ (3 : ZMod 1668576469005068046209)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1668576469005068046209 : ℕ)-1=2^7*(41*(179*(1776230230835549))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 41)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 179)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime1776230230835549 : Nat.Prime 1776230230835549)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime107813198851 : Nat.Prime 107813198851 := by
  apply lucas_primality _ (3 : ZMod 107813198851)
  · reduce_mod_char
  · intro q hq hd
    rw [show (107813198851 : ℕ)-1=2*(3*(5^2*(7*(1213*(84649))))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 7)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 1213)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 84649)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime37993159 : Nat.Prime 37993159 := by
  apply lucas_primality _ (3 : ZMod 37993159)
  · reduce_mod_char
  · intro q hq hd
    rw [show (37993159 : ℕ)-1=2*(3^3*(7*(100511))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 7)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 100511)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime11808555662383313927 : Nat.Prime 11808555662383313927 := by
  apply lucas_primality _ (5 : ZMod 11808555662383313927)
  · reduce_mod_char
  · intro q hq hd
    rw [show (11808555662383313927 : ℕ)-1=2*(317*(1741*(281581*(37993159)))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 317)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 1741)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 281581)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime37993159 : Nat.Prime 37993159)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma prime506060190832207779694850270816882633281 : Nat.Prime 506060190832207779694850270816882633281 := by
  apply lucas_primality _ (11 : ZMod 506060190832207779694850270816882633281)
  · reduce_mod_char
  · intro q hq hd
    rw [show (506060190832207779694850270816882633281 : ℕ)-1=2^6*(3*(5*(41*(10099*(107813198851*(11808555662383313927)))))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 5)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 41)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 10099)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime107813198851 : Nat.Prime 107813198851)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime11808555662383313927 : Nat.Prime 11808555662383313927)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma repeat_at_five {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hd : ∀ p ∈ S, S.card+3 ≤ p)
    (hb : (∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h19 : 19 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19)
    (hpn : p ∣ n) (hp5 : 5 ∣ p+1) : p ∈ S := by
  have no5 := no_square_below_kernel hs hd hb (p:=5) (by norm_num) (by decide) (by decide)
  have no19 := no_square_below_kernel hs hd hb (p:=19) (by norm_num) (by decide) (by decide)
  have e19 := exponent_one_of_present_small hn.2.ne' (by norm_num : Nat.Prime 19) h19 no19
  have he := even_of_collision hn hp hpn (by decide : Odd 5) no5
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,hn.2.ne'⟩)
    (by rw [e19]; decide) hp19 hp5
  exact (hs p).2 ⟨hp,hp2,square_of_positive_even hn hp hpn he⟩

set_option maxHeartbeats 1500000 in
/-- Divisibility by 31 forces distinct repeated primes via the binary component. -/
theorem period31 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hd : ∀ p ∈ S, S.card+3 ≤ p)
    (hb : (∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (ha : padicValNat 2 n % 32 = 16) (hF : 65537 ∈ S) (hT : 70657 ∈ S)
    (hk : 31 ∣ padicValNat 2 n) : False := by
  have ha0 : 0 < padicValNat 2 n := by omega
  have hr : padicValNat 2 n % 992 = 496 := by omega
  have lift (d : ℕ) (hf : d ∣ 2^496+1) : d ∣ 2^padicValNat 2 n+1 := lift_residue hf hr
  have m5953 : 5953 ∈ S := seed_repeat_if_missing_succ (d:=13) hn hs ha0 (by norm_num) (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have m251969 : 251969 ∈ S := seed_repeat_if_missing_succ (d:=37) hn hs ha0 (by norm_num) (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have m19301855478655894221313 : 19301855478655894221313 ∈ S := seed_repeat_if_missing_succ (d:=37) hn hs ha0 prime19301855478655894221313 (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have m32206359010364528536290817 : 32206359010364528536290817 ∈ S := seed_repeat_if_missing_succ (d:=61) hn hs ha0 prime32206359010364528536290817 (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  let C : ℕ := (2^496+1) / (61109712658285520436225440182202120944269084236162601976149889 : ℕ)
  obtain ⟨q,hp,hqc,hq3⟩ := prime_mod_three_two C (by decide +kernel)
  have avoids {b : ℕ} (hb : ¬ b ∣ C) : q ≠ b := fun e => hb (e ▸ hqc)
  have hqn : q ∣ n := hqc.trans (seed_divisor hn ha0 (by decide +kernel : Nat.Coprime C 2)
    (lift C (by decide +kernel)))
  have hqm := (repeated_even_of_three hn hs hd hb h5 hp (avoids (by decide +kernel))
    (avoids (by decide +kernel)) hqn (by omega)).1
  have hsub : ({65537, 70657, 5953, 251969, 19301855478655894221313, 32206359010364528536290817} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hF, hT, m5953, m251969, m19301855478655894221313, m32206359010364528536290817]
  have fresh : q ∉ ({65537, 70657, 5953, 251969, 19301855478655894221313, 32206359010364528536290817} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel)⟩
  have hc := Finset.card_le_card (Finset.insert_subset hqm hsub)
  rw [Finset.card_insert_of_notMem fresh, show ({65537, 70657, 5953, 251969, 19301855478655894221313, 32206359010364528536290817} : Finset ℕ).card = 6 by decide] at hc
  have upper : S.card ≤ 6 := by
    by_contra! hbig
    have subset : ({65537,70657,5953} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff,hF,hT,m5953]
    have bad := subprod_budget_at subset (show 7 ≤ S.card by omega) hd hb
    norm_num [Finset.prod_insert] at bad
  omega

set_option maxHeartbeats 1500000 in
/-- Divisibility by 73 forces distinct repeated primes via the binary component. -/
theorem period73 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hd : ∀ p ∈ S, S.card+3 ≤ p)
    (hb : (∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (ha : padicValNat 2 n % 32 = 16) (hF : 65537 ∈ S) (hT : 70657 ∈ S)
    (hk : 73 ∣ padicValNat 2 n) : False := by
  have ha0 : 0 < padicValNat 2 n := by omega
  have hr : padicValNat 2 n % 2336 = 1168 := by omega
  have lift (d : ℕ) (hf : d ∣ 2^1168+1) : d ∣ 2^padicValNat 2 n+1 := lift_residue hf hr
  have m4673 : 4673 ∈ S := seed_repeat_if_missing_succ (d:=41) hn hs ha0 (by norm_num) (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have dn1137948235396559809 : 1137948235396559809 ∣ n := seed_divisor hn ha0 (by decide) (lift _ (by decide +kernel))
  have m1137948235396559809 : 1137948235396559809 ∈ S := repeat_at_five hn hs hd hb h19 prime1137948235396559809 (by decide) (by decide) dn1137948235396559809 (by decide)
  let C : ℕ := (2^1168+1) / (348501655200380421765969409 : ℕ)
  obtain ⟨q,hp,hqc,hq3⟩ := prime_mod_three_two C (by decide +kernel)
  have avoids {b : ℕ} (hb : ¬ b ∣ C) : q ≠ b := fun e => hb (e ▸ hqc)
  have hqn : q ∣ n := hqc.trans (seed_divisor hn ha0 (by decide +kernel : Nat.Coprime C 2)
    (lift C (by decide +kernel)))
  have hqm := (repeated_even_of_three hn hs hd hb h5 hp (avoids (by decide +kernel))
    (avoids (by decide +kernel)) hqn (by omega)).1
  have hsub : ({65537, 70657, 4673, 1137948235396559809} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hF, hT, m4673, m1137948235396559809]
  have fresh : q ∉ ({65537, 70657, 4673, 1137948235396559809} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel)⟩
  have hc := Finset.card_le_card (Finset.insert_subset hqm hsub)
  rw [Finset.card_insert_of_notMem fresh, show ({65537, 70657, 4673, 1137948235396559809} : Finset ℕ).card = 4 by decide] at hc
  have upper : S.card ≤ 4 := by
    by_contra! hbig
    have subset : ({65537,70657,4673} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff,hF,hT,m4673]
    have bad := subprod_budget_at subset (show 5 ≤ S.card by omega) hd hb
    norm_num [Finset.prod_insert] at bad
  omega

set_option maxHeartbeats 1500000 in
/-- Divisibility by 41 forces distinct repeated primes via the binary component. -/
theorem period41 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hd : ∀ p ∈ S, S.card+3 ≤ p)
    (hb : (∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (ha : padicValNat 2 n % 32 = 16) (hF : 65537 ∈ S) (hT : 70657 ∈ S)
    (hk : 41 ∣ padicValNat 2 n) : {65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} ⊆ S ∧ (∃ q ∈ S, q ∉ ({65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} : Finset ℕ) ∧ q % 3 = 2) ∧ 8 ≤ S.card ∧ S.card ≤ 9 := by
  have ha0 : 0 < padicValNat 2 n := by omega
  have hr : padicValNat 2 n % 1312 = 656 := by omega
  have lift (d : ℕ) (hf : d ∣ 2^656+1) : d ∣ 2^padicValNat 2 n+1 := lift_residue hf hr
  have m7873 : 7873 ∈ S := seed_repeat_if_missing_succ (d:=127) hn hs ha0 (by norm_num) (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have m47402561 : 47402561 ∈ S := seed_repeat_if_missing_succ (d:=17) hn hs ha0 prime47402561 (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have m591100350038949953 : 591100350038949953 ∈ S := seed_repeat_if_missing_succ (d:=103) hn hs ha0 prime591100350038949953 (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  have dn1668576469005068046209 : 1668576469005068046209 ∣ n := seed_divisor hn ha0 (by decide) (lift _ (by decide +kernel))
  have m1668576469005068046209 : 1668576469005068046209 ∈ S := (repeated_even_of_three hn hs hd hb h5 prime1668576469005068046209 (by decide) (by decide) dn1668576469005068046209 (by decide)).1
  have m506060190832207779694850270816882633281 : 506060190832207779694850270816882633281 ∈ S := seed_repeat_if_missing_succ (d:=17) hn hs ha0 prime506060190832207779694850270816882633281 (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide) (by decide) (absent_in_low_list hl (by norm_num) (by decide) (by decide))
  let C : ℕ := (2^656+1) / (12207820100918206458613146540244134959824581332676060409110537754414500566040485979312892045057 : ℕ)
  obtain ⟨q,hp,hqc,hq3⟩ := prime_mod_three_two C (by decide +kernel)
  have avoids {b : ℕ} (hb : ¬ b ∣ C) : q ≠ b := fun e => hb (e ▸ hqc)
  have hqn : q ∣ n := hqc.trans (seed_divisor hn ha0 (by decide +kernel : Nat.Coprime C 2)
    (lift C (by decide +kernel)))
  have hqm := (repeated_even_of_three hn hs hd hb h5 hp (avoids (by decide +kernel))
    (avoids (by decide +kernel)) hqn (by omega)).1
  have hsub : ({65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hF, hT, m7873, m47402561, m591100350038949953, m1668576469005068046209, m506060190832207779694850270816882633281]
  have fresh : q ∉ ({65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel), avoids (by decide +kernel)⟩
  have hc := Finset.card_le_card (Finset.insert_subset hqm hsub)
  rw [Finset.card_insert_of_notMem fresh, show ({65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} : Finset ℕ).card = 7 by decide] at hc
  have upper : S.card ≤ 9 := by
    by_contra! hbig
    have subset : ({65537,70657,7873} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff,hF,hT,m7873]
    have bad := subprod_budget_at subset (show 10 ≤ S.card by omega) hd hb
    norm_num [Finset.prod_insert] at bad
  exact ⟨hsub, ⟨q,hqm,fresh,hq3⟩, hc,upper⟩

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    (¬ 3∣padicValNat 2 n) → (¬ 7∣padicValNat 2 n) → (¬ 43∣padicValNat 2 n) →
    n.factorization 65537%1024=512 → 70657∈S → S.card≤61 →
    (n.factorization 70657%64=32 ∨ 128∣n.factorization 70657) →
    (n.factorization 65537%13312=6656 → 13313∈S ∧ 279553∈S ∧ S.card≤14) →
    (¬ 31 ∣ padicValNat 2 n) → (¬ 73 ∣ padicValNat 2 n) →
    (¬ 41 ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    (¬ 3∣padicValNat 2 n) → (¬ 7∣padicValNat 2 n) → (¬ 43∣padicValNat 2 n) →
    n.factorization 65537%1024=512 → 70657∈S → S.card≤61 →
    (n.factorization 70657%64=32 ∨ 128∣n.factorization 70657) →
    (n.factorization 65537%13312=6656 → 13313∈S ∧ 279553∈S ∧ S.card≤14) →
    (¬ 31 ∣ padicValNat 2 n) → (¬ 73 ∣ padicValNat 2 n) →
    41 ∣ padicValNat 2 n → ({65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} : Finset ℕ) ⊆ S →
    (∃ q ∈ S, q ∉ ({65537, 70657, 7873, 47402561, 591100350038949953, 1668576469005068046209, 506060190832207779694850270816882633281} : Finset ℕ) ∧ q % 3 = 2) →
    8 ≤ S.card → S.card ≤ 9 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hs hsize hb h4 h3 h5 h7 h19 hsuper h16 h64 h31 hl h223 ha hF h512 hforce ha3 ha7 ha43 he hT hc h70 h13
  have no31 := period31 hn hs (fun p hp => (hsize p hp).2) hb h5 h19 hl ha hF hT
  have no73 := period73 hn hs (fun p hp => (hsize p hp).2) hb h5 h19 hl ha hF hT
  by_cases hk : 41 ∣ padicValNat 2 n
  · obtain ⟨sub,fresh,lo,hi⟩ := period41 hn hs (fun p hp => (hsize p hp).2) hb h5 h19 hl ha hF hT hk
    exact (hB n hn hns S hs hsize hb h4 h3 h5 h7 h19 hsuper h16 h64 h31 hl h223 ha hF h512 hforce ha3 ha7 ha43 he hT hc h70 h13 no31 no73 hk sub fresh lo hi).trans (le_max_right _ _)
  · exact (hA n hn hns S hs hsize hb h4 h3 h5 h7 h19 hsuper h16 h64 h31 hl h223 ha hF h512 hforce ha3 ha7 ha43 he hT hc h70 h13 no31 no73 hk).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1_H1_R1
