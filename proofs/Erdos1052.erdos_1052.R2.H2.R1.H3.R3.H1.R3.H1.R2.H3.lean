import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3_H1_R2.H3 := by
  show ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    c.primeFactors.card + S.card ≤ a + 1
  intro c a S hc ha hS heq
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2S : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h
    have := (hS p hp).2
    apply this
    subst h
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hu : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p _; omega
  have hw : (∏ p ∈ S, (1 + p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p _; omega
  have hP : (∏ p ∈ S, p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro p hp; exact (hS p hp).1.ne_zero
  have hPodd : ¬ 2 ∣ (∏ p ∈ S, p) := by
    intro h
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    exact h2S p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 hd).symm
  have hcodd : ¬ 2 ∣ c := by rwa [← even_iff_two_dvd, ← Nat.not_odd_iff_even, not_not]
  have hrhs : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have h1 : (2 ^ a * c) ≠ 0 := by positivity
    rw [Nat.factorization_mul (by positivity) hP, Nat.factorization_mul (by norm_num) h1,
      Nat.factorization_mul (by positivity) hc0]
    simp [Nat.factorization_eq_zero_of_not_dvd hcodd, Nat.factorization_eq_zero_of_not_dvd hPodd,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hlhs := congrArg (fun x => x.factorization 2) heq
  rw [Nat.factorization_mul hu hw, hrhs] at hlhs
  simp only [Finsupp.add_apply] at hlhs
  have hsum : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega)]
    simp [Finsupp.finset_sum_apply]
  have hb0 : 2 ^ a * c ≠ 0 := by positivity
  have hsub : c.primeFactors ⊆ (2 ^ a * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (2 ^ a)) hb0
  have hu_sum : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2
      = ∑ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega)]
    simp [Finsupp.finsetSum_apply]
  have hu_ge : c.primeFactors.card ≤
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 := by
    rw [hu_sum]
    calc c.primeFactors.card = ∑ p ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ c.primeFactors, (1 + p ^ (2 ^ a * c).factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpc := Nat.dvd_of_mem_primeFactors hp
        have hp2 : ¬ 2 ∣ p := by
          intro h2
          exact hcodd (h2.trans hpc)
        have hpodd : p % 2 = 1 := by omega
        have hodd : Odd (p ^ (2 ^ a * c).factorization p) := (Nat.odd_iff.2 hpodd).pow
        obtain ⟨k, hk⟩ := hodd
        have : 2 ^ 1 ∣ 1 + p ^ (2 ^ a * c).factorization p := by omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 this
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  have hw_ge : S.card ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [hsum]
    calc S.card = ∑ p ∈ S, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hodd : p % 2 = 1 := by
          rcases (hS p hp).1.eq_two_or_odd with h | h
          · exact absurd h (h2S p hp)
          · exact h
        have : 2 ^ 1 ∣ 1 + p := by omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 this
  omega
