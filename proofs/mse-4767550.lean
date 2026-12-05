import OMAStatements.S_mse_4767550
import Mathlib
open OMA.S_mse_4767550

lemma large_prime (M : Finset ℕ) (hM : IsLcmClosed M) :
    ∃ p, p.Prime ∧ nu p M = 0 := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (M.sup id + 1)
  refine ⟨p, hprime, ?_⟩
  unfold nu
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  apply le_of_eq
  apply padicValNat.eq_zero_of_not_dvd
  intro hdiv
  have hmpos := hM.2.1 m hm
  have hmle : m ≤ M.sup id := Finset.le_sup (f := id) hm
  have hle := Nat.le_of_dvd hmpos hdiv
  omega

lemma small_one : IsLcmClosed ({1,4} : Finset ℕ) := by
  norm_num [IsLcmClosed, Finset.mem_insert, Finset.mem_singleton]

lemma small_two : IsLcmClosed ({1,2,8} : Finset ℕ) := by
  norm_num [IsLcmClosed, Finset.mem_insert, Finset.mem_singleton]

lemma prime_one (p : ℕ) (hp : p.Prime) (h : 0 < nu p ({1,4} : Finset ℕ)) : p = 2 := by
  by_contra hne
  have hnot : ¬ p ∣ 4 := by
    intro hd
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ)^2 by simpa using hd)
    exact hne ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp this |>.resolve_left hp.ne_one)
  have hz : padicValNat p 4 = 0 := padicValNat.eq_zero_of_not_dvd hnot
  simp [nu, hz] at h

lemma prime_two (p : ℕ) (hp : p.Prime) (h : 0 < nu p ({1,2,8} : Finset ℕ)) : p = 2 := by
  by_contra hne
  have hnot : ¬ p ∣ 2 := by
    intro hd
    exact hne ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd |>.resolve_left hp.ne_one)
  have hz2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd hnot
  have hnot8 : ¬ p ∣ 8 := by
    intro hd
    apply hnot
    exact hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ)^3 by simpa using hd)
  have hz8 : padicValNat p 8 = 0 := padicValNat.eq_zero_of_not_dvd hnot8
  simp [nu, hz2, hz8] at h

theorem OMA.solution : type_of% @OMA.S_mse_4767550.main := by
  constructor
  · intro M hM
    obtain ⟨p, hp, hz⟩ := large_prime M hM
    exact ⟨p, hp, by simp [Conj1At, hz]⟩
  constructor
  · intro M hM
    obtain ⟨p, hp, hz⟩ := large_prime M hM
    exact ⟨p, hp, by simp [Conj2At, hz]; positivity⟩
  constructor
  · refine ⟨{1,4}, small_one, ?_⟩
    intro p hp hn
    have h := prime_one p hp hn
    subst p
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hv4 : padicValNat 2 4 = 2 := by simpa using (padicValNat.prime_pow (p := 2) 2)
    have hfilter : ({1,4} : Finset ℕ).filter (fun m => 2 ∣ m) = {4} := by decide
    norm_num [Conj1At, nu, hv4, hfilter]
  · refine ⟨{1,2,8}, small_two, ?_⟩
    intro p hp hn
    have h := prime_two p hp hn
    subst p
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hv2 : padicValNat 2 2 = 1 := by simpa using (padicValNat.prime_pow (p := 2) 1)
    have hv8 : padicValNat 2 8 = 3 := by simpa using (padicValNat.prime_pow (p := 2) 3)
    norm_num [Conj2At, nu, hv2, hv8]