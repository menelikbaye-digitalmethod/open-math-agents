import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1
-- Credit: @muhuuh
-- Induction on s = p·t with p prime: Ω(s) = Ω(t) + 1, and 2^t - 1 | 2^s - 1. It suffices that x^p - 1 (x = 2^t)
-- has a prime q not dividing x - 1. Every prime dividing both C = 1 + x + ... + x^(p-1) and x - 1 divides
-- C ≡ p (mod q), so equals p. If no new prime existed, C would be a power of p with p | x - 1, p odd; but LTE gives
-- v_p(x^p - 1) = v_p(x - 1) + 1, so C = p, contradicting C > p.

namespace OMA.MW118760

open Finset

lemma omega_eq (s : ℕ) :
    ∑ p ∈ s.primeFactors, s.factorization p = s.factorization.sum (fun _ k => k) := by
  rw [Finsupp.sum, Nat.support_factorization]

lemma omega_mul {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) :
    (p * t).factorization.sum (fun _ k => k) = t.factorization.sum (fun _ k => k) + 1 := by
  rw [Nat.factorization_mul hp.ne_zero ht,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hp.factorization,
    Finsupp.sum_single_index rfl]
  ring

/-- x^p - 1 has a prime factor not dividing x - 1 (x even, x ≥ 2, p prime). -/
lemma new_prime (x p : ℕ) (hx2 : 2 ≤ x) (hxe : Even x) (hp : p.Prime) :
    ∃ q, q.Prime ∧ q ∣ x ^ p - 1 ∧ ¬ q ∣ x - 1 := by
  have hCeq : (∑ k ∈ range p, x ^ k) * (x - 1) = x ^ p - 1 := by
    rw [Nat.geomSum_eq hx2]
    exact Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one x p)
  have hCgt : p < ∑ k ∈ range p, x ^ k := by
    have h1 : ∑ k ∈ range p, 1 < ∑ k ∈ range p, x ^ k := by
      apply Finset.sum_lt_sum
      · intro k _
        exact Nat.one_le_pow _ _ (by omega)
      · exact ⟨1, Finset.mem_range.mpr hp.one_lt, by rw [pow_one]; omega⟩
    simpa using h1
  have hcommon : ∀ q, q.Prime → q ∣ ∑ k ∈ range p, x ^ k → q ∣ x - 1 → q = p := by
    intro q hq hqC hqx
    have h1 : x ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega)).mpr hqx).symm
    have hmod : (∑ k ∈ range p, x ^ k) % q = p % q := by
      rw [Finset.sum_nat_mod]
      have hk : ∀ k ∈ range p, x ^ k % q = 1 % q := fun k _ => by
        have := h1.pow k
        rw [one_pow] at this
        exact this
      rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.one_mod_eq_one.mpr hq.one_lt.ne', mul_one]
    have hpq : q ∣ p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← hmod]
      exact Nat.mod_eq_zero_of_dvd hqC
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hpq
  by_contra hcon
  push_neg at hcon
  have hdivC : ∀ q, q ∣ ∑ k ∈ range p, x ^ k → q ∣ x ^ p - 1 := fun q hq => by
    rw [← hCeq]
    exact dvd_mul_of_dvd_left hq _
  have hall : ∀ q, q.Prime → q ∣ ∑ k ∈ range p, x ^ k → q = p := fun q hq hqC =>
    hcommon q hq hqC (hcon q hq (hdivC q hqC))
  have hp2 := hp.two_le
  have hC0 : ∑ k ∈ range p, x ^ k ≠ 0 := by omega
  have hC1 : ∑ k ∈ range p, x ^ k ≠ 1 := by omega
  have hCpow := Nat.eq_prime_pow_of_unique_prime_dvd hC0 (fun hd hdC => hall _ hd hdC)
  have hpC : p ∣ ∑ k ∈ range p, x ^ k := by
    obtain ⟨q, hq, hqC⟩ := Nat.exists_prime_and_dvd hC1
    have hqp := hall q hq hqC
    rw [hqp] at hqC
    exact hqC
  have hpx : p ∣ x - 1 := hcon p hp (hdivC p hpC)
  have hxodd : Odd (x - 1) := by
    obtain ⟨k, hk⟩ := hxe
    exact ⟨k - 1, by omega⟩
  have hpodd : Odd p := Odd.of_dvd_nat hxodd hpx
  have := Fact.mk hp
  have hpnx : ¬ p ∣ x := fun h => by
    have h' : p ∣ (x - 1) + 1 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)]
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hpx).mp h'))
  have hlte := padicValNat.pow_sub_pow hpodd (show 1 < x by omega) hpx hpnx hp.ne_zero
  rw [one_pow, padicValNat_self] at hlte
  have hx10 : x - 1 ≠ 0 := by omega
  have hmul := padicValNat.mul (p := p) hC0 hx10
  rw [hCeq, hlte] at hmul
  have hv : padicValNat p (∑ k ∈ range p, x ^ k) = 1 := by omega
  rw [hCpow, padicValNat.prime_pow] at hv
  rw [hv, pow_one] at hCpow
  omega

end OMA.MW118760

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 := by
  suffices h : ∀ s, 0 < s → s.factorization.sum (fun _ k => k) ≤ (2 ^ s - 1).primeFactors.card by
    intro s hs
    rw [OMA.MW118760.omega_eq]
    exact h s hs
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    by_cases h1 : s = 1
    · subst h1
      simp
    · obtain ⟨p, hp, hpd⟩ : ∃ p, p.Prime ∧ p ∣ s := ⟨s.minFac, Nat.minFac_prime h1, Nat.minFac_dvd s⟩
      obtain ⟨t, rfl⟩ := hpd
      have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at hs)
      have hts : t < p * t := by nlinarith [hp.two_le]
      have iht := ih t hts ht0
      rw [OMA.MW118760.omega_mul hp ht0.ne']
      have hx2 : 2 ≤ 2 ^ t := Nat.le_self_pow ht0.ne' 2
      have hxe : Even (2 ^ t) := (Nat.even_pow.mpr ⟨even_two, ht0.ne'⟩)
      obtain ⟨q, hq, hqs, hqt⟩ := OMA.MW118760.new_prime (2 ^ t) p hx2 hxe hp
      rw [← pow_mul, mul_comm] at hqs
      have hne : 2 ^ (p * t) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (p * t) := Nat.le_self_pow (by omega) 2
        omega
      have hsub' : (2 ^ t - 1).primeFactors ⊆ (2 ^ (p * t) - 1).primeFactors :=
        Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left t p)) hne
      have hss : (2 ^ t - 1).primeFactors ⊂ (2 ^ (p * t) - 1).primeFactors :=
        (Finset.ssubset_iff_of_subset hsub').mpr
          ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqs, hne⟩, fun h => hqt (Nat.dvd_of_mem_primeFactors h)⟩
      have := Finset.card_lt_card hss
      omega
