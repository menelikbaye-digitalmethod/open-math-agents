import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H4.R1.H1
-- Credit: @joaonevess
-- a = 401 mod 802. Two prime factors of 2^401+1 force two distinct sources of 5, contradicting S3.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem prime_33756563 : Nat.Prime 33756563 := by
  refine lucas_primality 33756563 (2 : ZMod 33756563) ?_ (fun q hq hd => ?_)
  · rw [show 33756563 - 1 = 33756562 from by norm_num]
    reduce_mod_char
  · have e : 33756563 - 1 = [2 ^ 1, 7 ^ 1, 311 ^ 1, 7753 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33756563 - 1) / 2 = 16878281 from by norm_num]
      have h2 : (2 : ZMod 33756563) ^ 16878281 = ((33756562 : ℕ) : ZMod 33756563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33756563 - 1) / 7 = 4822366 from by norm_num]
      have h2 : (2 : ZMod 33756563) ^ 4822366 = ((14403693 : ℕ) : ZMod 33756563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33756563 - 1) / 311 = 108542 from by norm_num]
      have h2 : (2 : ZMod 33756563) ^ 108542 = ((12874990 : ℕ) : ZMod 33756563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33756563 - 1) / 7753 = 4354 from by norm_num]
      have h2 : (2 : ZMod 33756563) ^ 4354 = ((10040377 : ℕ) : ZMod 33756563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_1080210017 : Nat.Prime 1080210017 := by
  refine lucas_primality 1080210017 (3 : ZMod 1080210017) ?_ (fun q hq hd => ?_)
  · rw [show 1080210017 - 1 = 1080210016 from by norm_num]
    reduce_mod_char
  · have e : 1080210017 - 1 = [2 ^ 5, 33756563 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1080210017 - 1) / 2 = 540105008 from by norm_num]
      have h2 : (3 : ZMod 1080210017) ^ 540105008 = ((1080210016 : ℕ) : ZMod 1080210017) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_33756563).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1080210017 - 1) / 33756563 = 32 from by norm_num]
      have h2 : (3 : ZMod 1080210017) ^ 32 = ((920439616 : ℕ) : ZMod 1080210017) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_47529240749 : Nat.Prime 47529240749 := by
  refine lucas_primality 47529240749 (2 : ZMod 47529240749) ?_ (fun q hq hd => ?_)
  · rw [show 47529240749 - 1 = 47529240748 from by norm_num]
    reduce_mod_char
  · have e : 47529240749 - 1 = [2 ^ 2, 11 ^ 1, 1080210017 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47529240749 - 1) / 2 = 23764620374 from by norm_num]
      have h2 : (2 : ZMod 47529240749) ^ 23764620374 = ((47529240748 : ℕ) : ZMod 47529240749) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47529240749 - 1) / 11 = 4320840068 from by norm_num]
      have h2 : (2 : ZMod 47529240749) ^ 4320840068 = ((19731128624 : ℕ) : ZMod 47529240749) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1080210017).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47529240749 - 1) / 1080210017 = 44 from by norm_num]
      have h2 : (2 : ZMod 47529240749) ^ 44 = ((6366967286 : ℕ) : ZMod 47529240749) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_3178641606717935496778334833 : Nat.Prime 3178641606717935496778334833 := by
  refine lucas_primality 3178641606717935496778334833 (11 : ZMod 3178641606717935496778334833) ?_ (fun q hq hd => ?_)
  · rw [show 3178641606717935496778334833 - 1 = 3178641606717935496778334832 from by norm_num]
    reduce_mod_char
  · have e : 3178641606717935496778334833 - 1 = [2 ^ 4, 3 ^ 1, 31 ^ 1, 59 ^ 1, 401 ^ 1, 6451 ^ 1, 294479 ^ 1, 47529240749 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 2 = 1589320803358967748389167416 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 1589320803358967748389167416 = ((3178641606717935496778334832 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 3 = 1059547202239311832259444944 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 1059547202239311832259444944 = ((445834767858520306382091050 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 31 = 102536826023159209573494672 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 102536826023159209573494672 = ((2899858951295049085246872639 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 59 = 53875281469795516894548048 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 53875281469795516894548048 = ((1897132815950272178901864327 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 401 = 7926787049171908969522032 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 7926787049171908969522032 = ((1528015296321092750445163695 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 6451 = 492736258985883660948432 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 492736258985883660948432 = ((134078135556626356539964649 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 294479 = 10794119807245798501008 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 10794119807245798501008 = ((2283957718093700498191297632 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_47529240749).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3178641606717935496778334833 - 1) / 47529240749 = 66877601169861168 from by norm_num]
      have h2 : (11 : ZMod 3178641606717935496778334833) ^ 66877601169861168 = ((269729190764052759165585471 : ℕ) : ZMod 3178641606717935496778334833) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_18885983617 : Nat.Prime 18885983617 := by
  refine lucas_primality 18885983617 (15 : ZMod 18885983617) ?_ (fun q hq hd => ?_)
  · rw [show 18885983617 - 1 = 18885983616 from by norm_num]
    reduce_mod_char
  · have e : 18885983617 - 1 = [2 ^ 7, 3 ^ 2, 401 ^ 1, 40883 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 2 = 9442991808 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 9442991808 = ((18885983616 : ℕ) : ZMod 18885983617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 3 = 6295327872 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 6295327872 = ((55734618 : ℕ) : ZMod 18885983617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 401 = 47097216 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 47097216 = ((4096 : ℕ) : ZMod 18885983617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 40883 = 461952 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 461952 = ((16030710709 : ℕ) : ZMod 18885983617) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_304612639 : Nat.Prime 304612639 := by
  refine lucas_primality 304612639 (7 : ZMod 304612639) ?_ (fun q hq hd => ?_)
  · rw [show 304612639 - 1 = 304612638 from by norm_num]
    reduce_mod_char
  · have e : 304612639 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 37 ^ 1, 124739 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 2 = 152306319 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 152306319 = ((304612638 : ℕ) : ZMod 304612639) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 3 = 101537546 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 101537546 = ((238655598 : ℕ) : ZMod 304612639) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 11 = 27692058 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 27692058 = ((207065366 : ℕ) : ZMod 304612639) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 37 = 8232774 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 8232774 = ((217112755 : ℕ) : ZMod 304612639) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (304612639 - 1) / 124739 = 2442 from by norm_num]
      have h2 : (7 : ZMod 304612639) ^ 2442 = ((241874646 : ℕ) : ZMod 304612639) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem k_step {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 401 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, S6, _, _⟩ := facts hP hK E
  have hdiv1 : 3178641606717935496778334833 ∣ 2 ^ 401 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have hdiv2 : 18885983617 ∣ 2 ^ 401 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have gp1 : 3178641606717935496778334833 ∈ P :=
    S2 3178641606717935496778334833 prime_3178641606717935496778334833 (by norm_num) (hnz (by norm_num)) (hdiv1.trans hd)
  have g619 : 619 ∈ P :=
    S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 3178641606717935496778334833 gp1 (by norm_num)
  have gp2 : 18885983617 ∈ P :=
    S2 18885983617 prime_18885983617 (by norm_num) (hnz (by norm_num)) (hdiv2.trans hd)
  have gq2 : 304612639 ∈ P :=
    S1 304612639 prime_304612639 (by norm_num) (hnz (by norm_num)) 18885983617 gp2 (by norm_num)
  have heq := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 619 g619 304612639 gq2 (by norm_num) (by norm_num)
  norm_num at heq

private theorem absurd_step {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 802 = 401) : False := by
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
  have hD : n.factorization 2 % (2 * 401) = 401 := by
    rw [ha]
    exact hcls
  exact k_step hP E (two_pow_add_one_dvd_of_odd_mul (d := 401) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H4_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_step h hiff hcls).elim
