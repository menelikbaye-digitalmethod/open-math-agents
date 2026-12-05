import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R3
-- Credit: @KevinBigham
-- H1 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →       let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x       let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y       ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →         (p ≠ r ∧ edge q p ∧ edge q r ∧ ∀ y, ¬ sole q y) ∨         (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q)

-- Any prime t > max 2 c dividing 1 + q (q in S) divides the left side of the
-- unitary-perfect balance, is coprime to 2 * b, hence is itself a member of S.
-- With thanks to the author of the parent reduction for the clean edge / sole setup.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H1 := by
  intro c hc _ a S b u _ _ hsub hS heq edge sole q hq p r hp hr hpr hlt
  have hqS := hS q hq
  have key : ∀ t : ℕ, t.Prime → t ∣ 1 + q → max 2 c < t → t ∈ S := by
    intro t ht htq hgt
    have h2 : 2 < t := lt_of_le_of_lt (le_max_left _ _) hgt
    have hct : c < t := lt_of_le_of_lt (le_max_right _ _) hgt
    have hcpos : 0 < c := hc.pos
    have htb : ¬ t ∣ b := by
      intro h
      have h' : t ∣ 2 ^ a * c := h
      rcases (Nat.Prime.dvd_mul ht).mp h' with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h1)
        omega
      · have := Nat.le_of_dvd hcpos h1
        omega
    have hdiv : t ∣ u * ∏ p ∈ S, (1 + p) :=
      Dvd.dvd.mul_left (htq.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hq)) u
    rw [heq] at hdiv
    rcases (Nat.Prime.dvd_mul ht).mp hdiv with h1 | h1
    · rcases (Nat.Prime.dvd_mul ht).mp h1 with h3 | h3
      · have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h3
        omega
      · exact absurd h3 htb
    · obtain ⟨s, hs, hts⟩ := (Prime.dvd_finset_prod_iff ht.prime _).mp h1
      have := (Nat.prime_dvd_prime_iff_eq ht (hS s hs).1).mp hts
      rw [this]
      exact hs
  have hpq : p ∣ 1 + q := (Dvd.intro _ rfl).trans hpr
  have hrq : r ∣ 1 + q := (Dvd.intro_left _ rfl).trans hpr
  have hpS := key p hp hpq (lt_of_lt_of_le hlt (min_le_left _ _))
  have hrS := key r hr hrq (lt_of_lt_of_le hlt (min_le_right _ _))
  by_cases hEq : p = r
  · right
    refine ⟨hEq, ⟨hpS, hpq⟩, ?_⟩
    subst hEq
    have h3q := (Finset.mem_Icc.mp (hsub hq)).1
    have hq2 : 2 ∣ 1 + q := by
      rcases hqS.1.eq_two_or_odd with h | h
      · omega
      · omega
    have hp2 : 2 < p := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
    have hcop : Nat.Coprime 2 (p ^ 2) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_primes Nat.prime_two hp]
      omega
    have hsq : p ^ 2 ∣ 1 + q := by
      rw [pow_two]
      exact hpr
    exact hcop.mul_dvd_of_dvd_of_dvd hq2 hsq
  · left
    refine ⟨hEq, ⟨hpS, hpq⟩, ⟨hrS, hrq⟩, ?_⟩
    intro y hy
    exact hEq ((hy.2 p ⟨hpS, hpq⟩).trans (hy.2 r ⟨hrS, hrq⟩).symm)
