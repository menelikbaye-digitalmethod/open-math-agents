import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 488, so 2^488 + 1 divides 2^a + 1.
-- Forced simple primes of n: 43 <- 257 (prime factor of 2^488 + 1); 172636312987669081431188969748662793231505794059 <- 1035817877926014488587133818491976759389034764353 (prime factor of 2^488 + 1).
-- Contradiction: 11 divides both 43 + 1 and 172636312987669081431188969748662793231505794059 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_41088989 : Nat.Prime 41088989 := by
  refine lucas_primality 41088989 (2 : ZMod 41088989) ?_ (fun q hq hd => ?_)
  · rw [show 41088989 - 1 = 41088988 from by norm_num]
    reduce_mod_char
  · have e : 41088989 - 1 = [2 ^ 2, 10272247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (41088989 - 1) / 2 = 20544494 from by norm_num]
      have h2 : (2 : ZMod 41088989) ^ 20544494 = ((41088988 : ℕ) : ZMod 41088989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (41088989 - 1) / 10272247 = 4 from by norm_num]
      have h2 : (2 : ZMod 41088989) ^ 4 = ((16 : ℕ) : ZMod 41088989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_23913791599 : Nat.Prime 23913791599 := by
  refine lucas_primality 23913791599 (3 : ZMod 23913791599) ?_ (fun q hq hd => ?_)
  · rw [show 23913791599 - 1 = 23913791598 from by norm_num]
    reduce_mod_char
  · have e : 23913791599 - 1 = [2 ^ 1, 3 ^ 1, 97 ^ 1, 41088989 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 2 = 11956895799 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 11956895799 = ((23913791598 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 3 = 7971263866 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 7971263866 = ((7534489922 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 97 = 246533934 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 246533934 = ((6905936498 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_41088989).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23913791599 - 1) / 41088989 = 582 from by norm_num]
      have h2 : (3 : ZMod 23913791599) ^ 582 = ((2423875703 : ℕ) : ZMod 23913791599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_30003977429 : Nat.Prime 30003977429 := by
  refine lucas_primality 30003977429 (2 : ZMod 30003977429) ?_ (fun q hq hd => ?_)
  · rw [show 30003977429 - 1 = 30003977428 from by norm_num]
    reduce_mod_char
  · have e : 30003977429 - 1 = [2 ^ 2, 107 ^ 1, 1051 ^ 1, 66701 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 2 = 15001988714 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 15001988714 = ((30003977428 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 107 = 280411004 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 280411004 = ((25371585421 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 1051 = 28548028 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 28548028 = ((1505153919 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (30003977429 - 1) / 66701 = 449828 from by norm_num]
      have h2 : (2 : ZMod 30003977429) ^ 449828 = ((10441240786 : ℕ) : ZMod 30003977429) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_39654649898881 : Nat.Prime 39654649898881 := by
  refine lucas_primality 39654649898881 (11 : ZMod 39654649898881) ?_ (fun q hq hd => ?_)
  · rw [show 39654649898881 - 1 = 39654649898880 from by norm_num]
    reduce_mod_char
  · have e : 39654649898881 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 17 ^ 1, 103 ^ 1, 11795239 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 2 = 19827324949440 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 19827324949440 = ((39654649898880 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 3 = 13218216632960 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 13218216632960 = ((3203987498103 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 5 = 7930929979776 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 7930929979776 = ((17242888774014 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 17 = 2332626464640 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 2332626464640 = ((33122663870131 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 103 = 384996600960 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 384996600960 = ((10413302103367 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (39654649898881 - 1) / 11795239 = 3361920 from by norm_num]
      have h2 : (11 : ZMod 39654649898881) ^ 3361920 = ((10062692313671 : ℕ) : ZMod 39654649898881) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine lucas_primality 406910649418155548474076559 (3 : ZMod 406910649418155548474076559) ?_ (fun q hq hd => ?_)
  · rw [show 406910649418155548474076559 - 1 = 406910649418155548474076558 from by norm_num]
    reduce_mod_char
  · have e : 406910649418155548474076559 - 1 = [2 ^ 1, 3 ^ 2, 19 ^ 1, 30003977429 ^ 1, 39654649898881 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 2 = 203455324709077774237038279 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 203455324709077774237038279 = ((406910649418155548474076558 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 3 = 135636883139385182824692186 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 135636883139385182824692186 = ((373224210996521114412544510 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 19 = 21416349969376607814425082 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 21416349969376607814425082 = ((79923301857745904566979260 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_30003977429).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 30003977429 = 13561890265417302 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 13561890265417302 = ((153253655268770349690508152 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_39654649898881).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (406910649418155548474076559 - 1) / 39654649898881 = 10261360280718 from by norm_num]
      have h2 : (3 : ZMod 406910649418155548474076559) ^ 10261360280718 = ((231594671585532463727952408 : ℕ) : ZMod 406910649418155548474076559) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine lucas_primality 1035817877926014488587133818491976759389034764353 (3 : ZMod 1035817877926014488587133818491976759389034764353) ?_ (fun q hq hd => ?_)
  · rw [show 1035817877926014488587133818491976759389034764353 - 1 = 1035817877926014488587133818491976759389034764352 from by norm_num]
    reduce_mod_char
  · have e : 1035817877926014488587133818491976759389034764353 - 1 = [2 ^ 6, 23 ^ 1, 29 ^ 1, 61 ^ 1, 40879 ^ 1, 23913791599 ^ 1, 406910649418155548474076559 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 2 = 517908938963007244293566909245988379694517382176 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 517908938963007244293566909245988379694517382176 = ((1035817877926014488587133818491976759389034764352 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 23 = 45035559909826716895092774717042467799523250624 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 45035559909826716895092774717042467799523250624 = ((532418040580480529627140381156817492440592802428 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 29 = 35717857859517740985763235120412991703070164288 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 35717857859517740985763235120412991703070164288 = ((805467152843935175360603942703039789107978338642 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 61 = 16980620949606794894871046204786504252279258432 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 16980620949606794894871046204786504252279258432 = ((927120828761776938383474758303029888210101607078 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 40879 = 25338630541990129127110100992978711793073088 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 25338630541990129127110100992978711793073088 = ((599328393087324891183605870052822243747740391379 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_23913791599).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 23913791599 = 43314665248204686781469589509739072448 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 43314665248204686781469589509739072448 = ((830585006701992133187521285071347477752447876274 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_406910649418155548474076559).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1035817877926014488587133818491976759389034764353 - 1) / 406910649418155548474076559 = 2545565910863079867328 from by norm_num]
      have h2 : (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 2545565910863079867328 = ((658985238008029023440986352329456901594638057862 : ℕ) : ZMod 1035817877926014488587133818491976759389034764353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_29039512946627 : Nat.Prime 29039512946627 := by
  refine lucas_primality 29039512946627 (2 : ZMod 29039512946627) ?_ (fun q hq hd => ?_)
  · rw [show 29039512946627 - 1 = 29039512946626 from by norm_num]
    reduce_mod_char
  · have e : 29039512946627 - 1 = [2 ^ 1, 7 ^ 1, 13 ^ 2, 7043 ^ 1, 1742677 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 2 = 14519756473313 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 14519756473313 = ((29039512946626 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 7 = 4148501849518 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 4148501849518 = ((9821549084690 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 13 = 2233808688202 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 2233808688202 = ((28481508141706 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 7043 = 4123173782 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 4123173782 = ((17773452077308 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29039512946627 - 1) / 1742677 = 16663738 from by norm_num]
      have h2 : (2 : ZMod 29039512946627) ^ 16663738 = ((27207431591355 : ℕ) : ZMod 29039512946627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_132025508897 : Nat.Prime 132025508897 := by
  refine lucas_primality 132025508897 (3 : ZMod 132025508897) ?_ (fun q hq hd => ?_)
  · rw [show 132025508897 - 1 = 132025508896 from by norm_num]
    reduce_mod_char
  · have e : 132025508897 - 1 = [2 ^ 5, 43 ^ 1, 1187 ^ 1, 80833 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 2 = 66012754448 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 66012754448 = ((132025508896 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 43 = 3070360672 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 3070360672 = ((63945542772 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 1187 = 111226208 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 111226208 = ((13123573493 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (132025508897 - 1) / 80833 = 1633312 from by norm_num]
      have h2 : (3 : ZMod 132025508897) ^ 1633312 = ((117755555055 : ℕ) : ZMod 132025508897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine lucas_primality 34905874893880942231853 (2 : ZMod 34905874893880942231853) ?_ (fun q hq hd => ?_)
  · rw [show 34905874893880942231853 - 1 = 34905874893880942231852 from by norm_num]
    reduce_mod_char
  · have e : 34905874893880942231853 - 1 = [2 ^ 2, 11 ^ 1, 13 ^ 1, 20327 ^ 1, 22739 ^ 1, 132025508897 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 2 = 17452937446940471115926 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 17452937446940471115926 = ((34905874893880942231852 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 11 = 3173261353989176566532 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 3173261353989176566532 = ((373234738294953777633 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 13 = 2685067299529303248604 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 2685067299529303248604 = ((31446733516879407488352 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 20327 = 1717217242774681076 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 1717217242774681076 = ((27151190871886312105948 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 22739 = 1535066401067810468 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 1535066401067810468 = ((8990698010033963719522 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_132025508897).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34905874893880942231853 - 1) / 132025508897 = 264387353516 from by norm_num]
      have h2 : (2 : ZMod 34905874893880942231853) ^ 264387353516 = ((31345408099790062276724 : ℕ) : ZMod 34905874893880942231853) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine lucas_primality 981624360245576690649742817048370330199387 (2 : ZMod 981624360245576690649742817048370330199387) ?_ (fun q hq hd => ?_)
  · rw [show 981624360245576690649742817048370330199387 - 1 = 981624360245576690649742817048370330199386 from by norm_num]
    reduce_mod_char
  · have e : 981624360245576690649742817048370330199387 - 1 = [2 ^ 1, 3 ^ 1, 103 ^ 1, 1567 ^ 1, 29039512946627 ^ 1, 34905874893880942231853 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 2 = 490812180122788345324871408524185165099693 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 490812180122788345324871408524185165099693 = ((981624360245576690649742817048370330199386 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 3 = 327208120081858896883247605682790110066462 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 327208120081858896883247605682790110066462 = ((534735071742894434574018786612322003604016 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 103 = 9530333594617249423783910845129809031062 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 9530333594617249423783910845129809031062 = ((669661159638804836479140852330997275642577 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 1567 = 626435456442614352680116666910255475558 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 626435456442614352680116666910255475558 = ((697879158699522726043707773905096312454976 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_29039512946627).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 29039512946627 = 33803058682483667742979836318 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 33803058682483667742979836318 = ((529078581745026988051256425689419722429903 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_34905874893880942231853).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (981624360245576690649742817048370330199387 - 1) / 34905874893880942231853 = 28122038574591266562 from by norm_num]
      have h2 : (2 : ZMod 981624360245576690649742817048370330199387) ^ 28122038574591266562 = ((200999575589203485466143358777468394722570 : ℕ) : ZMod 981624360245576690649742817048370330199387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine lucas_primality 151170151477818810360060393825449030850705599 (11 : ZMod 151170151477818810360060393825449030850705599) ?_ (fun q hq hd => ?_)
  · rw [show 151170151477818810360060393825449030850705599 - 1 = 151170151477818810360060393825449030850705598 from by norm_num]
    reduce_mod_char
  · have e : 151170151477818810360060393825449030850705599 - 1 = [2 ^ 1, 7 ^ 1, 11 ^ 1, 981624360245576690649742817048370330199387 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 2 = 75585075738909405180030196912724515425352799 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 75585075738909405180030196912724515425352799 = ((151170151477818810360060393825449030850705598 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 7 = 21595735925402687194294341975064147264386514 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 21595735925402687194294341975064147264386514 = ((71919068442981945001304191533577721199981652 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 11 = 13742741043438073669096399438677184622791418 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 13742741043438073669096399438677184622791418 = ((54900456502842492096255667981047833312017729 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_981624360245576690649742817048370330199387).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (151170151477818810360060393825449030850705599 - 1) / 981624360245576690649742817048370330199387 = 154 from by norm_num]
      have h2 : (11 : ZMod 151170151477818810360060393825449030850705599) ^ 154 = ((25236506869975981863497784963887124780123806 : ℕ) : ZMod 151170151477818810360060393825449030850705599) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine lucas_primality 172636312987669081431188969748662793231505794059 (2 : ZMod 172636312987669081431188969748662793231505794059) ?_ (fun q hq hd => ?_)
  · rw [show 172636312987669081431188969748662793231505794059 - 1 = 172636312987669081431188969748662793231505794058 from by norm_num]
    reduce_mod_char
  · have e : 172636312987669081431188969748662793231505794059 - 1 = [2 ^ 1, 571 ^ 1, 151170151477818810360060393825449030850705599 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172636312987669081431188969748662793231505794059 - 1) / 2 = 86318156493834540715594484874331396615752897029 from by norm_num]
      have h2 : (2 : ZMod 172636312987669081431188969748662793231505794059) ^ 86318156493834540715594484874331396615752897029 = ((172636312987669081431188969748662793231505794058 : ℕ) : ZMod 172636312987669081431188969748662793231505794059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172636312987669081431188969748662793231505794059 - 1) / 571 = 302340302955637620720120787650898061701411198 from by norm_num]
      have h2 : (2 : ZMod 172636312987669081431188969748662793231505794059) ^ 302340302955637620720120787650898061701411198 = ((72324866848345640127849888076157957867248791683 : ℕ) : ZMod 172636312987669081431188969748662793231505794059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_151170151477818810360060393825449030850705599).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (172636312987669081431188969748662793231505794059 - 1) / 151170151477818810360060393825449030850705599 = 1142 from by norm_num]
      have h2 : (2 : ZMod 172636312987669081431188969748662793231505794059) ^ 1142 = ((112590168711800986191129986599862106206614035115 : ℕ) : ZMod 172636312987669081431188969748662793231505794059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `488` when a power of `3` is the only repeated odd prime power. -/
theorem k_d488 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 488 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 488 = (2 ^ 200) ^ 2 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g1035817877926014488587133818491976759389034764353 : 1035817877926014488587133818491976759389034764353 ∈ P :=
    S2 1035817877926014488587133818491976759389034764353 prime_1035817877926014488587133818491976759389034764353 (by norm_num) (hnz (by norm_num)) (R 1035817877926014488587133818491976759389034764353 (by norm_num))
  have g172636312987669081431188969748662793231505794059 : 172636312987669081431188969748662793231505794059 ∈ P :=
    S1 172636312987669081431188969748662793231505794059 prime_172636312987669081431188969748662793231505794059 (by norm_num) (hnz (by norm_num)) 1035817877926014488587133818491976759389034764353 g1035817877926014488587133818491976759389034764353 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 172636312987669081431188969748662793231505794059 g172636312987669081431188969748662793231505794059 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 488) = 488 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d488 hP E (two_pow_add_one_dvd_of_odd_mul (d := 488) hD)
