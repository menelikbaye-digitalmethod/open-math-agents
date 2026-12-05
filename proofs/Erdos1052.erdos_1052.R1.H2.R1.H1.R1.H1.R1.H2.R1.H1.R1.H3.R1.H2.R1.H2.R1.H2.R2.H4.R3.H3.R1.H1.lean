import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1544, so 2^1544 + 1 divides 2^a + 1.
-- Forced simple primes of n: 37057 (prime factor of 2^1544 + 1); 31564691484812973455619452714322119681 (prime factor of 2^1544 + 1).
-- Contradiction: 7 divides both 37057 + 1 and 31564691484812973455619452714322119681 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_1831882271 : Nat.Prime 1831882271 := by
  refine lucas_primality 1831882271 (7 : ZMod 1831882271) ?_ (fun q hq hd => ?_)
  · rw [show 1831882271 - 1 = 1831882270 from by norm_num]
    reduce_mod_char
  · have e : 1831882271 - 1 = [2 ^ 1, 5 ^ 1, 3119 ^ 1, 58733 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1831882271 - 1) / 2 = 915941135 from by norm_num]
      have h2 : (7 : ZMod 1831882271) ^ 915941135 = ((1831882270 : ℕ) : ZMod 1831882271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1831882271 - 1) / 5 = 366376454 from by norm_num]
      have h2 : (7 : ZMod 1831882271) ^ 366376454 = ((1217211817 : ℕ) : ZMod 1831882271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1831882271 - 1) / 3119 = 587330 from by norm_num]
      have h2 : (7 : ZMod 1831882271) ^ 587330 = ((162951856 : ℕ) : ZMod 1831882271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1831882271 - 1) / 58733 = 31190 from by norm_num]
      have h2 : (7 : ZMod 1831882271) ^ 31190 = ((35132615 : ℕ) : ZMod 1831882271) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_86574721 : Nat.Prime 86574721 := by
  refine lucas_primality 86574721 (11 : ZMod 86574721) ?_ (fun q hq hd => ?_)
  · rw [show 86574721 - 1 = 86574720 from by norm_num]
    reduce_mod_char
  · have e : 86574721 - 1 = [2 ^ 7, 3 ^ 1, 5 ^ 1, 67 ^ 1, 673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86574721 - 1) / 2 = 43287360 from by norm_num]
      have h2 : (11 : ZMod 86574721) ^ 43287360 = ((86574720 : ℕ) : ZMod 86574721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86574721 - 1) / 3 = 28858240 from by norm_num]
      have h2 : (11 : ZMod 86574721) ^ 28858240 = ((83857743 : ℕ) : ZMod 86574721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86574721 - 1) / 5 = 17314944 from by norm_num]
      have h2 : (11 : ZMod 86574721) ^ 17314944 = ((16327968 : ℕ) : ZMod 86574721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86574721 - 1) / 67 = 1292160 from by norm_num]
      have h2 : (11 : ZMod 86574721) ^ 1292160 = ((71139331 : ℕ) : ZMod 86574721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86574721 - 1) / 673 = 128640 from by norm_num]
      have h2 : (11 : ZMod 86574721) ^ 128640 = ((49818067 : ℕ) : ZMod 86574721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_47616096551 : Nat.Prime 47616096551 := by
  refine lucas_primality 47616096551 (7 : ZMod 47616096551) ?_ (fun q hq hd => ?_)
  · rw [show 47616096551 - 1 = 47616096550 from by norm_num]
    reduce_mod_char
  · have e : 47616096551 - 1 = [2 ^ 1, 5 ^ 2, 11 ^ 1, 86574721 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47616096551 - 1) / 2 = 23808048275 from by norm_num]
      have h2 : (7 : ZMod 47616096551) ^ 23808048275 = ((47616096550 : ℕ) : ZMod 47616096551) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47616096551 - 1) / 5 = 9523219310 from by norm_num]
      have h2 : (7 : ZMod 47616096551) ^ 9523219310 = ((24903838690 : ℕ) : ZMod 47616096551) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47616096551 - 1) / 11 = 4328736050 from by norm_num]
      have h2 : (7 : ZMod 47616096551) ^ 4328736050 = ((30229701710 : ℕ) : ZMod 47616096551) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_86574721).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47616096551 - 1) / 86574721 = 550 from by norm_num]
      have h2 : (7 : ZMod 47616096551) ^ 550 = ((33193390721 : ℕ) : ZMod 47616096551) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1245514201104379165363 : Nat.Prime 1245514201104379165363 := by
  refine lucas_primality 1245514201104379165363 (3 : ZMod 1245514201104379165363) ?_ (fun q hq hd => ?_)
  · rw [show 1245514201104379165363 - 1 = 1245514201104379165362 from by norm_num]
    reduce_mod_char
  · have e : 1245514201104379165363 - 1 = [2 ^ 1, 3 ^ 4, 13 ^ 1, 157 ^ 1, 79111 ^ 1, 47616096551 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1245514201104379165363 - 1) / 2 = 622757100552189582681 from by norm_num]
      have h2 : (3 : ZMod 1245514201104379165363) ^ 622757100552189582681 = ((1245514201104379165362 : ℕ) : ZMod 1245514201104379165363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1245514201104379165363 - 1) / 3 = 415171400368126388454 from by norm_num]
      have h2 : (3 : ZMod 1245514201104379165363) ^ 415171400368126388454 = ((106386150508540967231 : ℕ) : ZMod 1245514201104379165363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1245514201104379165363 - 1) / 13 = 95808784700336858874 from by norm_num]
      have h2 : (3 : ZMod 1245514201104379165363) ^ 95808784700336858874 = ((80606580362017846315 : ℕ) : ZMod 1245514201104379165363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1245514201104379165363 - 1) / 157 = 7933211472002415066 from by norm_num]
      have h2 : (3 : ZMod 1245514201104379165363) ^ 7933211472002415066 = ((849272905553651299165 : ℕ) : ZMod 1245514201104379165363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1245514201104379165363 - 1) / 79111 = 15743881395815742 from by norm_num]
      have h2 : (3 : ZMod 1245514201104379165363) ^ 15743881395815742 = ((784174204112599712679 : ℕ) : ZMod 1245514201104379165363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_47616096551).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1245514201104379165363 - 1) / 47616096551 = 26157419262 from by norm_num]
      have h2 : (3 : ZMod 1245514201104379165363) ^ 26157419262 = ((283035305276365294978 : ℕ) : ZMod 1245514201104379165363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_31942895365945771388863597711223 : Nat.Prime 31942895365945771388863597711223 := by
  refine lucas_primality 31942895365945771388863597711223 (7 : ZMod 31942895365945771388863597711223) ?_ (fun q hq hd => ?_)
  · rw [show 31942895365945771388863597711223 - 1 = 31942895365945771388863597711222 from by norm_num]
    reduce_mod_char
  · have e : 31942895365945771388863597711223 - 1 = [2 ^ 1, 7 ^ 1, 1831882271 ^ 1, 1245514201104379165363 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31942895365945771388863597711223 - 1) / 2 = 15971447682972885694431798855611 from by norm_num]
      have h2 : (7 : ZMod 31942895365945771388863597711223) ^ 15971447682972885694431798855611 = ((31942895365945771388863597711222 : ℕ) : ZMod 31942895365945771388863597711223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31942895365945771388863597711223 - 1) / 7 = 4563270766563681626980513958746 from by norm_num]
      have h2 : (7 : ZMod 31942895365945771388863597711223) ^ 4563270766563681626980513958746 = ((29966931542461927207155960720448 : ℕ) : ZMod 31942895365945771388863597711223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1831882271).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31942895365945771388863597711223 - 1) / 1831882271 = 17437198815461308315082 from by norm_num]
      have h2 : (7 : ZMod 31942895365945771388863597711223) ^ 17437198815461308315082 = ((14999027192085963537109112994420 : ℕ) : ZMod 31942895365945771388863597711223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1245514201104379165363).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31942895365945771388863597711223 - 1) / 1245514201104379165363 = 25646351794 from by norm_num]
      have h2 : (7 : ZMod 31942895365945771388863597711223) ^ 25646351794 = ((3720477564046962642397402676235 : ℕ) : ZMod 31942895365945771388863597711223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_31564691484812973455619452714322119681 : Nat.Prime 31564691484812973455619452714322119681 := by
  refine lucas_primality 31564691484812973455619452714322119681 (31 : ZMod 31564691484812973455619452714322119681) ?_ (fun q hq hd => ?_)
  · rw [show 31564691484812973455619452714322119681 - 1 = 31564691484812973455619452714322119680 from by norm_num]
    reduce_mod_char
  · have e : 31564691484812973455619452714322119681 - 1 = [2 ^ 10, 5 ^ 1, 193 ^ 1, 31942895365945771388863597711223 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31564691484812973455619452714322119681 - 1) / 2 = 15782345742406486727809726357161059840 from by norm_num]
      have h2 : (31 : ZMod 31564691484812973455619452714322119681) ^ 15782345742406486727809726357161059840 = ((31564691484812973455619452714322119680 : ℕ) : ZMod 31564691484812973455619452714322119681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31564691484812973455619452714322119681 - 1) / 5 = 6312938296962594691123890542864423936 from by norm_num]
      have h2 : (31 : ZMod 31564691484812973455619452714322119681) ^ 6312938296962594691123890542864423936 = ((18846356316760233371333764727441248658 : ℕ) : ZMod 31564691484812973455619452714322119681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31564691484812973455619452714322119681 - 1) / 193 = 163547624273642349510981620281461760 from by norm_num]
      have h2 : (31 : ZMod 31564691484812973455619452714322119681) ^ 163547624273642349510981620281461760 = ((8485776857125980738015573242837050148 : ℕ) : ZMod 31564691484812973455619452714322119681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_31942895365945771388863597711223).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31564691484812973455619452714322119681 - 1) / 31942895365945771388863597711223 = 988160 from by norm_num]
      have h2 : (31 : ZMod 31564691484812973455619452714322119681) ^ 988160 = ((8833554456262252581358907102446016831 : ℕ) : ZMod 31564691484812973455619452714322119681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `1544` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1544 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1544 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1544 = (2 ^ 200) ^ 7 * 2 ^ 144 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 144 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37057 : 37057 ∈ P :=
    S2 37057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37057 (by norm_num))
  have g31564691484812973455619452714322119681 : 31564691484812973455619452714322119681 ∈ P :=
    S2 31564691484812973455619452714322119681 prime_31564691484812973455619452714322119681 (by norm_num) (hnz (by norm_num)) (R 31564691484812973455619452714322119681 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 37057 g37057 31564691484812973455619452714322119681 g31564691484812973455619452714322119681 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H3_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 1544) = 1544 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1544 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1544) hD)
