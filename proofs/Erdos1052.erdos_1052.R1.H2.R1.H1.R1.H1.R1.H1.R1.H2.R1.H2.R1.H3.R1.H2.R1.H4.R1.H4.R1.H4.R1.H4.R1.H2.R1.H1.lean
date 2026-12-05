import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib
-- Same statement as proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H3.R1.H2.lean (proved by ReSparkOS); proof adapted to this step.


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2248, so 2^2248 + 1 divides 2^a + 1.
-- Forced simple primes of n: 46643 <- 3649242312614474433351969822813739057633 (prime factor of 2^2248 + 1).
-- Contradiction: 13 ^ 2 divides 46643 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_54660981897803 : Nat.Prime 54660981897803 := by
  refine lucas_primality 54660981897803 (2 : ZMod 54660981897803) ?_ (fun q hq hd => ?_)
  · rw [show 54660981897803 - 1 = 54660981897802 from by norm_num]
    reduce_mod_char
  · have e : 54660981897803 - 1 = [2 ^ 1, 7 ^ 1, 140167 ^ 1, 27855029 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54660981897803 - 1) / 2 = 27330490948901 from by norm_num]
      have h2 : (2 : ZMod 54660981897803) ^ 27330490948901 = ((54660981897802 : ℕ) : ZMod 54660981897803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54660981897803 - 1) / 7 = 7808711699686 from by norm_num]
      have h2 : (2 : ZMod 54660981897803) ^ 7808711699686 = ((36486613611138 : ℕ) : ZMod 54660981897803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54660981897803 - 1) / 140167 = 389970406 from by norm_num]
      have h2 : (2 : ZMod 54660981897803) ^ 389970406 = ((36892991004438 : ℕ) : ZMod 54660981897803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54660981897803 - 1) / 27855029 = 1962338 from by norm_num]
      have h2 : (2 : ZMod 54660981897803) ^ 1962338 = ((8177140870018 : ℕ) : ZMod 54660981897803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_589793557 : Nat.Prime 589793557 := by
  refine lucas_primality 589793557 (5 : ZMod 589793557) ?_ (fun q hq hd => ?_)
  · rw [show 589793557 - 1 = 589793556 from by norm_num]
    reduce_mod_char
  · have e : 589793557 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 113 ^ 1, 39541 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (589793557 - 1) / 2 = 294896778 from by norm_num]
      have h2 : (5 : ZMod 589793557) ^ 294896778 = ((589793556 : ℕ) : ZMod 589793557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (589793557 - 1) / 3 = 196597852 from by norm_num]
      have h2 : (5 : ZMod 589793557) ^ 196597852 = ((206185517 : ℕ) : ZMod 589793557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (589793557 - 1) / 11 = 53617596 from by norm_num]
      have h2 : (5 : ZMod 589793557) ^ 53617596 = ((82123785 : ℕ) : ZMod 589793557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (589793557 - 1) / 113 = 5219412 from by norm_num]
      have h2 : (5 : ZMod 589793557) ^ 5219412 = ((489847796 : ℕ) : ZMod 589793557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (589793557 - 1) / 39541 = 14916 from by norm_num]
      have h2 : (5 : ZMod 589793557) ^ 14916 = ((298449908 : ℕ) : ZMod 589793557) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1958346987901459 : Nat.Prime 1958346987901459 := by
  refine lucas_primality 1958346987901459 (3 : ZMod 1958346987901459) ?_ (fun q hq hd => ?_)
  · rw [show 1958346987901459 - 1 = 1958346987901458 from by norm_num]
    reduce_mod_char
  · have e : 1958346987901459 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 11 ^ 1, 7187 ^ 1, 589793557 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1958346987901459 - 1) / 2 = 979173493950729 from by norm_num]
      have h2 : (3 : ZMod 1958346987901459) ^ 979173493950729 = ((1958346987901458 : ℕ) : ZMod 1958346987901459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1958346987901459 - 1) / 3 = 652782329300486 from by norm_num]
      have h2 : (3 : ZMod 1958346987901459) ^ 652782329300486 = ((1328941577468778 : ℕ) : ZMod 1958346987901459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1958346987901459 - 1) / 7 = 279763855414494 from by norm_num]
      have h2 : (3 : ZMod 1958346987901459) ^ 279763855414494 = ((1025449604488283 : ℕ) : ZMod 1958346987901459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1958346987901459 - 1) / 11 = 178031544354678 from by norm_num]
      have h2 : (3 : ZMod 1958346987901459) ^ 178031544354678 = ((1170778201893297 : ℕ) : ZMod 1958346987901459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1958346987901459 - 1) / 7187 = 272484623334 from by norm_num]
      have h2 : (3 : ZMod 1958346987901459) ^ 272484623334 = ((792700499092208 : ℕ) : ZMod 1958346987901459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_589793557).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1958346987901459 - 1) / 589793557 = 3320394 from by norm_num]
      have h2 : (3 : ZMod 1958346987901459) ^ 3320394 = ((1516644959650289 : ℕ) : ZMod 1958346987901459) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3649242312614474433351969822813739057633 : Nat.Prime 3649242312614474433351969822813739057633 := by
  refine lucas_primality 3649242312614474433351969822813739057633 (5 : ZMod 3649242312614474433351969822813739057633) ?_ (fun q hq hd => ?_)
  · rw [show 3649242312614474433351969822813739057633 - 1 = 3649242312614474433351969822813739057632 from by norm_num]
    reduce_mod_char
  · have e : 3649242312614474433351969822813739057633 - 1 = [2 ^ 5, 3 ^ 2, 223 ^ 1, 281 ^ 1, 1889 ^ 1, 54660981897803 ^ 1, 1958346987901459 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 2 = 1824621156307237216675984911406869528816 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 1824621156307237216675984911406869528816 = ((3649242312614474433351969822813739057632 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 3 = 1216414104204824811117323274271246352544 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 1216414104204824811117323274271246352544 = ((2977205113074150191880332174293774476834 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 223 = 16364315303203921225793586649388964384 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 16364315303203921225793586649388964384 = ((3555343032592795816247887237770077361216 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 281 = 12986627447026599406946511824959925472 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 12986627447026599406946511824959925472 = ((387780052114582896783149601886947867916 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 1889 = 1931838175020897000186326004665822688 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 1931838175020897000186326004665822688 = ((1171016306872003285336031603086684480743 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_54660981897803).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 54660981897803 = 66761375041474495984458144 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 66761375041474495984458144 = ((2683536582687984733605696817508586973616 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1958346987901459).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3649242312614474433351969822813739057633 - 1) / 1958346987901459 = 1863429890187621172556448 from by norm_num]
      have h2 : (5 : ZMod 3649242312614474433351969822813739057633) ^ 1863429890187621172556448 = ((3104792613215881333274999715101943936253 : ℕ) : ZMod 3649242312614474433351969822813739057633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2248` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2248 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2248 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2248 = (2 ^ 200) ^ 11 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3649242312614474433351969822813739057633 : 3649242312614474433351969822813739057633 ∈ P :=
    S2 3649242312614474433351969822813739057633 prime_3649242312614474433351969822813739057633 (by norm_num) (hnz (by norm_num)) (R 3649242312614474433351969822813739057633 (by norm_num))
  have g46643 : 46643 ∈ P :=
    S1 46643 (by norm_num) (by norm_num) (hnz (by norm_num)) 3649242312614474433351969822813739057633 g3649242312614474433351969822813739057633 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 46643 g46643 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 2248) = 2248 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2248 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2248) hD)
