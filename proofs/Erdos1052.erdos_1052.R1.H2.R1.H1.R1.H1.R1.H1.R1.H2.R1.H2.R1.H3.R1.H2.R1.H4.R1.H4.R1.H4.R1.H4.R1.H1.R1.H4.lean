import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1192, so 2^1192 + 1 divides 2^a + 1.
-- Forced simple primes of n: 4911038083507045127173 <- 127686990171183173306497 <- 255373980342366346612993 (prime factor of 2^1192 + 1).
-- Contradiction: 29 ^ 2 divides 4911038083507045127173 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- One prime-factor case of a Lucas primality certificate. -/
private lemma lc (n b a e r : ℕ) (he : (n - 1) / a = e) (h2 : (b : ZMod n) ^ e = (r : ZMod n))
    (hr : r % n ≠ 1 % n) : (b : ZMod n) ^ ((n - 1) / a) ≠ 1 := by
  rw [he, h2]
  exact zmod_ne_one hr

theorem prime_286314449 : Nat.Prime 286314449 := by
  refine lucas_primality 286314449 (3 : ZMod 286314449) ?_ (fun q hq hd => ?_)
  · rw [show 286314449 - 1 = 286314448 from by norm_num]
    reduce_mod_char
  · have e : 286314449 - 1 = [2 ^ 4, 7 ^ 4, 29 ^ 1, 257 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 286314449 3 2 143157224 286314448 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 286314449 3 7 40902064 97374298 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 286314449 3 29 9872912 39547739 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 286314449 3 257 1114064 228971298 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_17599749180031 : Nat.Prime 17599749180031 := by
  refine lucas_primality 17599749180031 (3 : ZMod 17599749180031) ?_ (fun q hq hd => ?_)
  · rw [show 17599749180031 - 1 = 17599749180030 from by norm_num]
    reduce_mod_char
  · have e : 17599749180031 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 683 ^ 1, 286314449 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 17599749180031 3 2 8799874590015 17599749180030 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 17599749180031 3 3 5866583060010 15751415249163 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 17599749180031 3 5 3519949836006 9862456404923 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 17599749180031 3 683 25768300410 16838480051340 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_286314449).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 17599749180031 3 286314449 61470 13617703399221 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  refine lucas_primality 255373980342366346612993 (5 : ZMod 255373980342366346612993) ?_ (fun q hq hd => ?_)
  · rw [show 255373980342366346612993 - 1 = 255373980342366346612992 from by norm_num]
    reduce_mod_char
  · have e : 255373980342366346612993 - 1 = [2 ^ 8, 3 ^ 3, 73 ^ 1, 149 ^ 1, 193 ^ 1, 17599749180031 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 255373980342366346612993 5 2 127686990171183173306496 255373980342366346612992 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 255373980342366346612993 5 3 85124660114122115537664 22932707797696418682331 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 255373980342366346612993 5 73 3498273703320086939904 36275591316544759013733 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 255373980342366346612993 5 149 1713919331156821118208 180275137940754449190615 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 255373980342366346612993 5 193 1323181245297234956544 124951582845797941587572 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_17599749180031).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 255373980342366346612993 5 17599749180031 14510092032 64472601618284941146396 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  refine lucas_primality 127686990171183173306497 (5 : ZMod 127686990171183173306497) ?_ (fun q hq hd => ?_)
  · rw [show 127686990171183173306497 - 1 = 127686990171183173306496 from by norm_num]
    reduce_mod_char
  · have e : 127686990171183173306497 - 1 = [2 ^ 7, 3 ^ 3, 73 ^ 1, 149 ^ 1, 193 ^ 1, 17599749180031 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 127686990171183173306497 5 2 63843495085591586653248 127686990171183173306496 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 127686990171183173306497 5 3 42562330057061057768832 41483421852617724122840 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 127686990171183173306497 5 73 1749136851660043469952 97787649811576245142455 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 127686990171183173306497 5 149 856959665578410559104 111802133209601597933905 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 127686990171183173306497 5 193 661590622648617478272 107630972752727655062751 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_17599749180031).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 127686990171183173306497 5 17599749180031 7255046016 78407580811925375778693 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_222830857 : Nat.Prime 222830857 := by
  refine lucas_primality 222830857 (5 : ZMod 222830857) ?_ (fun q hq hd => ?_)
  · rw [show 222830857 - 1 = 222830856 from by norm_num]
    reduce_mod_char
  · have e : 222830857 - 1 = [2 ^ 3, 3 ^ 2, 3094873 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 222830857 5 2 111415428 222830856 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 222830857 5 3 74276952 213919202 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 222830857 5 3094873 72 143623600 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_13369851421 : Nat.Prime 13369851421 := by
  refine lucas_primality 13369851421 (6 : ZMod 13369851421) ?_ (fun q hq hd => ?_)
  · rw [show 13369851421 - 1 = 13369851420 from by norm_num]
    reduce_mod_char
  · have e : 13369851421 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 222830857 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 13369851421 6 2 6684925710 13369851420 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 13369851421 6 3 4456617140 6490014887 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 13369851421 6 5 2673970284 9611709134 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_222830857).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 13369851421 6 222830857 60 9307325057 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_1443943953469 : Nat.Prime 1443943953469 := by
  refine lucas_primality 1443943953469 (2 : ZMod 1443943953469) ?_ (fun q hq hd => ?_)
  · rw [show 1443943953469 - 1 = 1443943953468 from by norm_num]
    reduce_mod_char
  · have e : 1443943953469 - 1 = [2 ^ 2, 3 ^ 3, 13369851421 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 1443943953469 2 2 721971976734 1443943953468 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 1443943953469 2 3 481314651156 899081573693 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_13369851421).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 1443943953469 2 13369851421 108 360029314856 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_11060896584475326863 : Nat.Prime 11060896584475326863 := by
  refine lucas_primality 11060896584475326863 (5 : ZMod 11060896584475326863) ?_ (fun q hq hd => ?_)
  · rw [show 11060896584475326863 - 1 = 11060896584475326862 from by norm_num]
    reduce_mod_char
  · have e : 11060896584475326863 - 1 = [2 ^ 1, 7 ^ 1, 13 ^ 1, 42089 ^ 1, 1443943953469 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 11060896584475326863 5 2 5530448292237663431 11060896584475326862 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 11060896584475326863 5 7 1580128083496475266 10936688126328322915 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 11060896584475326863 5 13 850838198805794374 6581245857143983664 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 11060896584475326863 5 42089 262797799531358 5967450183377658595 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1443943953469).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 11060896584475326863 5 1443943953469 7660198 8932256964366167765 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

theorem prime_4911038083507045127173 : Nat.Prime 4911038083507045127173 := by
  refine lucas_primality 4911038083507045127173 (2 : ZMod 4911038083507045127173) ?_ (fun q hq hd => ?_)
  · rw [show 4911038083507045127173 - 1 = 4911038083507045127172 from by norm_num]
    reduce_mod_char
  · have e : 4911038083507045127173 - 1 = [2 ^ 2, 3 ^ 1, 37 ^ 1, 11060896584475326863 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 4911038083507045127173 2 2 2455519041753522563586 4911038083507045127172 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 4911038083507045127173 2 3 1637012694502348375724 1242716868524409138346 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 4911038083507045127173 2 37 132730759013703922356 33349169526311427721 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_11060896584475326863).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact lc 4911038083507045127173 2 11060896584475326863 444 1603343772387981013538 (by norm_num) (by push_cast; reduce_mod_char) (by norm_num)

/-- `a` is not an odd multiple of `1192` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1192 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1192 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1192 = (2 ^ 200) ^ 5 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g255373980342366346612993 : 255373980342366346612993 ∈ P :=
    S2 255373980342366346612993 prime_255373980342366346612993 (by norm_num) (hnz (by norm_num)) (R 255373980342366346612993 (by norm_num))
  have g127686990171183173306497 : 127686990171183173306497 ∈ P :=
    S1 127686990171183173306497 prime_127686990171183173306497 (by norm_num) (hnz (by norm_num)) 255373980342366346612993 g255373980342366346612993 (by norm_num)
  have g4911038083507045127173 : 4911038083507045127173 ∈ P :=
    S1 4911038083507045127173 prime_4911038083507045127173 (by norm_num) (hnz (by norm_num)) 127686990171183173306497 g127686990171183173306497 (by norm_num)
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4911038083507045127173 g4911038083507045127173 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have hD : n.factorization 2 % (2 * 1192) = 1192 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1192 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1192) hD)
