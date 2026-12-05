import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2


-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2
-- Credit: @ReSparkOS
--
-- The step says: a = padicValNat 2 n is bounded for unitary perfect n whose only repeated odd prime
-- is 3, when a = 8k mod 16k for one of k = 467, 563, 431.
-- This reduction splits it into its classes, one hypothesis per k (a an odd multiple of 3736, 4504, 3448).
-- In the class of k, 2^(8k) + 1 divides 2^a + 1, and each class has its own obstruction, which uses
-- only prime factors of 2^(8k) + 1 (taken from factordb.com and re-verified), not the exponent of 3:
--   H(k = 467): forced primes 19 <- 15350438805385608347041 (prime factor of 2^3736 + 1); 839 <- 15350438805385608347041 (prime factor of 2^3736 + 1); contradiction: 5 divides both 19 + 1 and 839 + 1.
--   H(k = 563): forced primes 257 (prime factor of 2^4504 + 1); 66158065584378473947201 (prime factor of 2^4504 + 1); contradiction: 43 divides both 257 + 1 and 66158065584378473947201 + 1.
--   H(k = 431): forced primes P27 (prime factor of 2^3448 + 1); 478579 <- P27 (prime factor of 2^3448 + 1); contradiction: 5 divides both P27 + 1 and 478579 + 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 3736 mod 7472. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 7472 = 3736 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4504 mod 9008. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 9008 = 4504 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 3448 mod 6896. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 6896 = 3448 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨A1 + A2 + A3, fun n x0 x1 ⟨k, hk, hc⟩ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · have := h1 n x0 x1 (by omega)
    omega
  · have := h2 n x0 x1 (by omega)
    omega
  · have := h3 n x0 x1 (by omega)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1

namespace Child1


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3736, so 2^3736 + 1 divides 2^a + 1.
-- Forced simple primes of n: 19 <- 15350438805385608347041 (prime factor of 2^3736 + 1); 839 <- 15350438805385608347041 (prime factor of 2^3736 + 1).
-- Contradiction: 5 divides both 19 + 1 and 839 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_1791868291657 : Nat.Prime 1791868291657 := by
  refine lucas_primality 1791868291657 (7 : ZMod 1791868291657) ?_ (fun q hq hd => ?_)
  · rw [show 1791868291657 - 1 = 1791868291656 from by norm_num]
    reduce_mod_char
  · have e : 1791868291657 - 1 = [2 ^ 3, 3 ^ 1, 4591 ^ 1, 16262509 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1791868291657 - 1) / 2 = 895934145828 from by norm_num]
      have h2 : (7 : ZMod 1791868291657) ^ 895934145828 = ((1791868291656 : ℕ) : ZMod 1791868291657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1791868291657 - 1) / 3 = 597289430552 from by norm_num]
      have h2 : (7 : ZMod 1791868291657) ^ 597289430552 = ((343921549072 : ℕ) : ZMod 1791868291657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1791868291657 - 1) / 4591 = 390300216 from by norm_num]
      have h2 : (7 : ZMod 1791868291657) ^ 390300216 = ((1724170672764 : ℕ) : ZMod 1791868291657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1791868291657 - 1) / 16262509 = 110184 from by norm_num]
      have h2 : (7 : ZMod 1791868291657) ^ 110184 = ((263439757949 : ℕ) : ZMod 1791868291657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_15350438805385608347041 : Nat.Prime 15350438805385608347041 := by
  refine lucas_primality 15350438805385608347041 (7 : ZMod 15350438805385608347041) ?_ (fun q hq hd => ?_)
  · rw [show 15350438805385608347041 - 1 = 15350438805385608347040 from by norm_num]
    reduce_mod_char
  · have e : 15350438805385608347041 - 1 = [2 ^ 5, 3 ^ 2, 5 ^ 1, 467 ^ 1, 12739 ^ 1, 1791868291657 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15350438805385608347041 - 1) / 2 = 7675219402692804173520 from by norm_num]
      have h2 : (7 : ZMod 15350438805385608347041) ^ 7675219402692804173520 = ((15350438805385608347040 : ℕ) : ZMod 15350438805385608347041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15350438805385608347041 - 1) / 3 = 5116812935128536115680 from by norm_num]
      have h2 : (7 : ZMod 15350438805385608347041) ^ 5116812935128536115680 = ((9028746719482181001147 : ℕ) : ZMod 15350438805385608347041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15350438805385608347041 - 1) / 5 = 3070087761077121669408 from by norm_num]
      have h2 : (7 : ZMod 15350438805385608347041) ^ 3070087761077121669408 = ((2567567605518286174641 : ℕ) : ZMod 15350438805385608347041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15350438805385608347041 - 1) / 467 = 32870318641082673120 from by norm_num]
      have h2 : (7 : ZMod 15350438805385608347041) ^ 32870318641082673120 = ((12297658301536707016434 : ℕ) : ZMod 15350438805385608347041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15350438805385608347041 - 1) / 12739 = 1204995588773499360 from by norm_num]
      have h2 : (7 : ZMod 15350438805385608347041) ^ 1204995588773499360 = ((6498129103338063380799 : ℕ) : ZMod 15350438805385608347041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1791868291657).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15350438805385608347041 - 1) / 1791868291657 = 8566722720 from by norm_num]
      have h2 : (7 : ZMod 15350438805385608347041) ^ 8566722720 = ((3772492562460952784385 : ℕ) : ZMod 15350438805385608347041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3736` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3736 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3736 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3736 = (2 ^ 200) ^ 18 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15350438805385608347041 : 15350438805385608347041 ∈ P :=
    S2 15350438805385608347041 prime_15350438805385608347041 (by norm_num) (hnz (by norm_num)) (R 15350438805385608347041 (by norm_num))
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 15350438805385608347041 g15350438805385608347041 (by norm_num)
  have g839 : 839 ∈ P :=
    S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 15350438805385608347041 g15350438805385608347041 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 839 g839 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem child1_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 3736) = 3736 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3736 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3736) hD)

end Child1

namespace Child2


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4504, so 2^4504 + 1 divides 2^a + 1.
-- Forced simple primes of n: 257 (prime factor of 2^4504 + 1); 66158065584378473947201 (prime factor of 2^4504 + 1).
-- Contradiction: 43 divides both 257 + 1 and 66158065584378473947201 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_150366613 : Nat.Prime 150366613 := by
  refine lucas_primality 150366613 (2 : ZMod 150366613) ?_ (fun q hq hd => ?_)
  · rw [show 150366613 - 1 = 150366612 from by norm_num]
    reduce_mod_char
  · have e : 150366613 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 1139141 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 2 = 75183306 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 75183306 = ((150366612 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 3 = 50122204 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 50122204 = ((70711397 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 11 = 13669692 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 13669692 = ((41805737 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 1139141 = 132 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 132 = ((72662757 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3308065487 : Nat.Prime 3308065487 := by
  refine lucas_primality 3308065487 (10 : ZMod 3308065487) ?_ (fun q hq hd => ?_)
  · rw [show 3308065487 - 1 = 3308065486 from by norm_num]
    reduce_mod_char
  · have e : 3308065487 - 1 = [2 ^ 1, 11 ^ 1, 150366613 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3308065487 - 1) / 2 = 1654032743 from by norm_num]
      have h2 : (10 : ZMod 3308065487) ^ 1654032743 = ((3308065486 : ℕ) : ZMod 3308065487) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3308065487 - 1) / 11 = 300733226 from by norm_num]
      have h2 : (10 : ZMod 3308065487) ^ 300733226 = ((2169249501 : ℕ) : ZMod 3308065487) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_150366613).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3308065487 - 1) / 150366613 = 22 from by norm_num]
      have h2 : (10 : ZMod 3308065487) ^ 22 = ((1724399334 : ℕ) : ZMod 3308065487) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_19848392923 : Nat.Prime 19848392923 := by
  refine lucas_primality 19848392923 (2 : ZMod 19848392923) ?_ (fun q hq hd => ?_)
  · rw [show 19848392923 - 1 = 19848392922 from by norm_num]
    reduce_mod_char
  · have e : 19848392923 - 1 = [2 ^ 1, 3 ^ 1, 3308065487 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19848392923 - 1) / 2 = 9924196461 from by norm_num]
      have h2 : (2 : ZMod 19848392923) ^ 9924196461 = ((19848392922 : ℕ) : ZMod 19848392923) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19848392923 - 1) / 3 = 6616130974 from by norm_num]
      have h2 : (2 : ZMod 19848392923) ^ 6616130974 = ((15261280082 : ℕ) : ZMod 19848392923) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3308065487).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19848392923 - 1) / 3308065487 = 6 from by norm_num]
      have h2 : (2 : ZMod 19848392923) ^ 6 = ((64 : ℕ) : ZMod 19848392923) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_66158065584378473947201 : Nat.Prime 66158065584378473947201 := by
  refine lucas_primality 66158065584378473947201 (31 : ZMod 66158065584378473947201) ?_ (fun q hq hd => ?_)
  · rw [show 66158065584378473947201 - 1 = 66158065584378473947200 from by norm_num]
    reduce_mod_char
  · have e : 66158065584378473947201 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 2, 137 ^ 1, 563 ^ 1, 3001 ^ 1, 19848392923 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 2 = 33079032792189236973600 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 33079032792189236973600 = ((66158065584378473947200 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 3 = 22052688528126157982400 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 22052688528126157982400 = ((7686689511802212029922 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 5 = 13231613116875694789440 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 13231613116875694789440 = ((58018443935458048392436 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 137 = 482905588207142145600 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 482905588207142145600 = ((28074120286003822111247 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 563 = 117509885585041694400 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 117509885585041694400 = ((41809167221090281815178 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 3001 = 22045340081432347200 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 22045340081432347200 = ((44903903941555493264936 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_19848392923).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 19848392923 = 3333169886400 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 3333169886400 = ((52213447264363955391512 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `4504` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4504 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4504 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4504 = (2 ^ 200) ^ 22 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g66158065584378473947201 : 66158065584378473947201 ∈ P :=
    S2 66158065584378473947201 prime_66158065584378473947201 (by norm_num) (hnz (by norm_num)) (R 66158065584378473947201 (by norm_num))
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 66158065584378473947201 g66158065584378473947201 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem child2_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 4504) = 4504 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4504 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4504) hD)

end Child2

namespace Child3


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3448, so 2^3448 + 1 divides 2^a + 1.
-- Forced simple primes of n: 148364611617059392599025409 (prime factor of 2^3448 + 1); 478579 <- 148364611617059392599025409 (prime factor of 2^3448 + 1).
-- Contradiction: 5 divides both 148364611617059392599025409 + 1 and 478579 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_74215911901 : Nat.Prime 74215911901 := by
  refine lucas_primality 74215911901 (6 : ZMod 74215911901) ?_ (fun q hq hd => ?_)
  · rw [show 74215911901 - 1 = 74215911900 from by norm_num]
    reduce_mod_char
  · have e : 74215911901 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 2, 13 ^ 1, 19029721 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 2 = 37107955950 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 37107955950 = ((74215911900 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 3 = 24738637300 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 24738637300 = ((38966471664 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 5 = 14843182380 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 14843182380 = ((67691212277 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 13 = 5708916300 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 5708916300 = ((38367760957 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 19029721 = 3900 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 3900 = ((73518400421 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_10093364018537 : Nat.Prime 10093364018537 := by
  refine lucas_primality 10093364018537 (3 : ZMod 10093364018537) ?_ (fun q hq hd => ?_)
  · rw [show 10093364018537 - 1 = 10093364018536 from by norm_num]
    reduce_mod_char
  · have e : 10093364018537 - 1 = [2 ^ 3, 17 ^ 1, 74215911901 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10093364018537 - 1) / 2 = 5046682009268 from by norm_num]
      have h2 : (3 : ZMod 10093364018537) ^ 5046682009268 = ((10093364018536 : ℕ) : ZMod 10093364018537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10093364018537 - 1) / 17 = 593727295208 from by norm_num]
      have h2 : (3 : ZMod 10093364018537) ^ 593727295208 = ((4019431299924 : ℕ) : ZMod 10093364018537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_74215911901).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10093364018537 - 1) / 74215911901 = 136 from by norm_num]
      have h2 : (3 : ZMod 10093364018537) ^ 136 = ((1749282516231 : ℕ) : ZMod 10093364018537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_148364611617059392599025409 : Nat.Prime 148364611617059392599025409 := by
  refine lucas_primality 148364611617059392599025409 (3 : ZMod 148364611617059392599025409) ?_ (fun q hq hd => ?_)
  · rw [show 148364611617059392599025409 - 1 = 148364611617059392599025408 from by norm_num]
    reduce_mod_char
  · have e : 148364611617059392599025409 - 1 = [2 ^ 8, 7 ^ 1, 431 ^ 1, 673 ^ 1, 28279 ^ 1, 10093364018537 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 2 = 74182305808529696299512704 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 74182305808529696299512704 = ((148364611617059392599025408 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 7 = 21194944516722770371289344 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 21194944516722770371289344 = ((64425703656146420640551113 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 431 = 344233437626587917863168 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 344233437626587917863168 = ((17975021999551401234177463 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 673 = 220452617558780672509696 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 220452617558780672509696 = ((15815850389806391516250451 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 28279 = 5246458913577544913152 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 5246458913577544913152 = ((93138401754690063549112110 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_10093364018537).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 10093364018537 = 14699223305984 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 14699223305984 = ((7822362639918036330698551 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3448` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3448 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3448 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3448 = (2 ^ 200) ^ 17 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148364611617059392599025409 : 148364611617059392599025409 ∈ P :=
    S2 148364611617059392599025409 prime_148364611617059392599025409 (by norm_num) (hnz (by norm_num)) (R 148364611617059392599025409 (by norm_num))
  have g478579 : 478579 ∈ P :=
    S1 478579 (by norm_num) (by norm_num) (hnz (by norm_num)) 148364611617059392599025409 g148364611617059392599025409 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 148364611617059392599025409 g148364611617059392599025409 478579 g478579 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem child3_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 3448) = 3448 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3448 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3448) hD)

end Child3


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2.H2 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1.main
    Child1.child1_solution Child2.child2_solution Child3.child3_solution
