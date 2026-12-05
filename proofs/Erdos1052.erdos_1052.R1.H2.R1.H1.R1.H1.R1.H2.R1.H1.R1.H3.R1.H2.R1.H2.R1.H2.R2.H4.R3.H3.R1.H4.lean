import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H3.R1.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1256, so 2^1256 + 1 divides 2^a + 1.
-- Forced simple primes of n: 311 <- 8238389 <- 4914060388472339641563884985215767969679703073 (prime factor of 2^1256 + 1); 883 <- 8238389 <- 4914060388472339641563884985215767969679703073 (prime factor of 2^1256 + 1).
-- Contradiction: 13 divides both 311 + 1 and 883 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_104927549 : Nat.Prime 104927549 := by
  refine lucas_primality 104927549 (2 : ZMod 104927549) ?_ (fun q hq hd => ?_)
  · rw [show 104927549 - 1 = 104927548 from by norm_num]
    reduce_mod_char
  · have e : 104927549 - 1 = [2 ^ 2, 11 ^ 1, 349 ^ 1, 6833 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (104927549 - 1) / 2 = 52463774 from by norm_num]
      have h2 : (2 : ZMod 104927549) ^ 52463774 = ((104927548 : ℕ) : ZMod 104927549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (104927549 - 1) / 11 = 9538868 from by norm_num]
      have h2 : (2 : ZMod 104927549) ^ 9538868 = ((47461049 : ℕ) : ZMod 104927549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (104927549 - 1) / 349 = 300652 from by norm_num]
      have h2 : (2 : ZMod 104927549) ^ 300652 = ((102610448 : ℕ) : ZMod 104927549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (104927549 - 1) / 6833 = 15356 from by norm_num]
      have h2 : (2 : ZMod 104927549) ^ 15356 = ((84300370 : ℕ) : ZMod 104927549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1956358519 : Nat.Prime 1956358519 := by
  refine lucas_primality 1956358519 (3 : ZMod 1956358519) ?_ (fun q hq hd => ?_)
  · rw [show 1956358519 - 1 = 1956358518 from by norm_num]
    reduce_mod_char
  · have e : 1956358519 - 1 = [2 ^ 1, 3 ^ 1, 23 ^ 1, 1753 ^ 1, 8087 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1956358519 - 1) / 2 = 978179259 from by norm_num]
      have h2 : (3 : ZMod 1956358519) ^ 978179259 = ((1956358518 : ℕ) : ZMod 1956358519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1956358519 - 1) / 3 = 652119506 from by norm_num]
      have h2 : (3 : ZMod 1956358519) ^ 652119506 = ((573772722 : ℕ) : ZMod 1956358519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1956358519 - 1) / 23 = 85059066 from by norm_num]
      have h2 : (3 : ZMod 1956358519) ^ 85059066 = ((1101606383 : ℕ) : ZMod 1956358519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1956358519 - 1) / 1753 = 1116006 from by norm_num]
      have h2 : (3 : ZMod 1956358519) ^ 1116006 = ((1657534353 : ℕ) : ZMod 1956358519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1956358519 - 1) / 8087 = 241914 from by norm_num]
      have h2 : (3 : ZMod 1956358519) ^ 241914 = ((1375432164 : ℕ) : ZMod 1956358519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_9853243409469116689 : Nat.Prime 9853243409469116689 := by
  refine lucas_primality 9853243409469116689 (13 : ZMod 9853243409469116689) ?_ (fun q hq hd => ?_)
  · rw [show 9853243409469116689 - 1 = 9853243409469116688 from by norm_num]
    reduce_mod_char
  · have e : 9853243409469116689 - 1 = [2 ^ 4, 3 ^ 1, 104927549 ^ 1, 1956358519 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9853243409469116689 - 1) / 2 = 4926621704734558344 from by norm_num]
      have h2 : (13 : ZMod 9853243409469116689) ^ 4926621704734558344 = ((9853243409469116688 : ℕ) : ZMod 9853243409469116689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9853243409469116689 - 1) / 3 = 3284414469823038896 from by norm_num]
      have h2 : (13 : ZMod 9853243409469116689) ^ 3284414469823038896 = ((3193166933123784042 : ℕ) : ZMod 9853243409469116689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_104927549).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9853243409469116689 - 1) / 104927549 = 93905208912 from by norm_num]
      have h2 : (13 : ZMod 9853243409469116689) ^ 93905208912 = ((8182916098492731839 : ℕ) : ZMod 9853243409469116689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1956358519).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (9853243409469116689 - 1) / 1956358519 = 5036522352 from by norm_num]
      have h2 : (13 : ZMod 9853243409469116689) ^ 5036522352 = ((1834716723099044364 : ℕ) : ZMod 9853243409469116689) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3008137661922881535269 : Nat.Prime 3008137661922881535269 := by
  refine lucas_primality 3008137661922881535269 (2 : ZMod 3008137661922881535269) ?_ (fun q hq hd => ?_)
  · rw [show 3008137661922881535269 - 1 = 3008137661922881535268 from by norm_num]
    reduce_mod_char
  · have e : 3008137661922881535269 - 1 = [2 ^ 2, 13 ^ 1, 206897 ^ 1, 7237457 ^ 1, 38632621 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3008137661922881535269 - 1) / 2 = 1504068830961440767634 from by norm_num]
      have h2 : (2 : ZMod 3008137661922881535269) ^ 1504068830961440767634 = ((3008137661922881535268 : ℕ) : ZMod 3008137661922881535269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3008137661922881535269 - 1) / 13 = 231395204763298579636 from by norm_num]
      have h2 : (2 : ZMod 3008137661922881535269) ^ 231395204763298579636 = ((1033448105887163691101 : ℕ) : ZMod 3008137661922881535269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3008137661922881535269 - 1) / 206897 = 14539300530809444 from by norm_num]
      have h2 : (2 : ZMod 3008137661922881535269) ^ 14539300530809444 = ((1034668028449277035472 : ℕ) : ZMod 3008137661922881535269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3008137661922881535269 - 1) / 7237457 = 415634616125924 from by norm_num]
      have h2 : (2 : ZMod 3008137661922881535269) ^ 415634616125924 = ((123616478623136670418 : ℕ) : ZMod 3008137661922881535269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3008137661922881535269 - 1) / 38632621 = 77865223328308 from by norm_num]
      have h2 : (2 : ZMod 3008137661922881535269) ^ 77865223328308 = ((1686216441557661045202 : ℕ) : ZMod 3008137661922881535269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4914060388472339641563884985215767969679703073 : Nat.Prime 4914060388472339641563884985215767969679703073 := by
  refine lucas_primality 4914060388472339641563884985215767969679703073 (13 : ZMod 4914060388472339641563884985215767969679703073) ?_ (fun q hq hd => ?_)
  · rw [show 4914060388472339641563884985215767969679703073 - 1 = 4914060388472339641563884985215767969679703072 from by norm_num]
    reduce_mod_char
  · have e : 4914060388472339641563884985215767969679703073 - 1 = [2 ^ 5, 3 ^ 1, 11 ^ 1, 157 ^ 1, 9853243409469116689 ^ 1, 3008137661922881535269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4914060388472339641563884985215767969679703073 - 1) / 2 = 2457030194236169820781942492607883984839851536 from by norm_num]
      have h2 : (13 : ZMod 4914060388472339641563884985215767969679703073) ^ 2457030194236169820781942492607883984839851536 = ((4914060388472339641563884985215767969679703072 : ℕ) : ZMod 4914060388472339641563884985215767969679703073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4914060388472339641563884985215767969679703073 - 1) / 3 = 1638020129490779880521294995071922656559901024 from by norm_num]
      have h2 : (13 : ZMod 4914060388472339641563884985215767969679703073) ^ 1638020129490779880521294995071922656559901024 = ((3751994441609593860606325596898533840787730533 : ℕ) : ZMod 4914060388472339641563884985215767969679703073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4914060388472339641563884985215767969679703073 - 1) / 11 = 446732762588394512869444089565069815425427552 from by norm_num]
      have h2 : (13 : ZMod 4914060388472339641563884985215767969679703073) ^ 446732762588394512869444089565069815425427552 = ((3833258912029176374997175603144665727023470041 : ℕ) : ZMod 4914060388472339641563884985215767969679703073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4914060388472339641563884985215767969679703073 - 1) / 157 = 31299747697276048672381433026852025284584096 from by norm_num]
      have h2 : (13 : ZMod 4914060388472339641563884985215767969679703073) ^ 31299747697276048672381433026852025284584096 = ((3519499236605024079999324825721306865836849187 : ℕ) : ZMod 4914060388472339641563884985215767969679703073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_9853243409469116689).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4914060388472339641563884985215767969679703073 - 1) / 9853243409469116689 = 498725159245518375495318048 from by norm_num]
      have h2 : (13 : ZMod 4914060388472339641563884985215767969679703073) ^ 498725159245518375495318048 = ((4288164738995384166691637413629460859814716572 : ℕ) : ZMod 4914060388472339641563884985215767969679703073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3008137661922881535269).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4914060388472339641563884985215767969679703073 - 1) / 3008137661922881535269 = 1633588931342703794102688 from by norm_num]
      have h2 : (13 : ZMod 4914060388472339641563884985215767969679703073) ^ 1633588931342703794102688 = ((3635836347928933078569045297280009022276199545 : ℕ) : ZMod 4914060388472339641563884985215767969679703073) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `1256` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1256 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1256 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1256 = (2 ^ 200) ^ 6 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4914060388472339641563884985215767969679703073 : 4914060388472339641563884985215767969679703073 ∈ P :=
    S2 4914060388472339641563884985215767969679703073 prime_4914060388472339641563884985215767969679703073 (by norm_num) (hnz (by norm_num)) (R 4914060388472339641563884985215767969679703073 (by norm_num))
  have g8238389 : 8238389 ∈ P :=
    S1 8238389 (by norm_num) (by norm_num) (hnz (by norm_num)) 4914060388472339641563884985215767969679703073 g4914060388472339641563884985215767969679703073 (by norm_num)
  have g311 : 311 ∈ P :=
    S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 8238389 g8238389 (by norm_num)
  have g883 : 883 ∈ P :=
    S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 8238389 g8238389 (by norm_num)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 883 g883 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H3_R1.H4 := by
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
  have hD : n.factorization 2 % (2 * 1256) = 1256 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1256 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1256) hD)
