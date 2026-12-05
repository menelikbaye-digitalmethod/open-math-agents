import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1
import Mathlib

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

theorem OMA.solution :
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
