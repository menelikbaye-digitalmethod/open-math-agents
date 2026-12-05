import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H1 := by
  intro c a hc ha S
  dsimp only
  intro heq
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hpa : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpa hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
      Finset.insert_eq]
  have h2nm : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac : ∀ p, (2 ^ a * c).factorization p = (Finsupp.single 2 a) p + c.factorization p := by
    intro p
    rw [Nat.factorization_mul hpa hc0, Finsupp.add_apply, Nat.factorization_pow,
      Nat.prime_two.factorization]
    simp
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  have hu : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
      = (2 ^ a + 1) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
    rw [hpf, Finset.prod_insert h2nm, hfac 2, hc2, Finsupp.single_eq_same, add_zero,
      add_comm 1 (2 ^ a)]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := fun h => h2nm (h ▸ hp)
    rw [hfac p]
    simp [Finsupp.single_apply, Ne.symm hp2]
  refine ⟨hu, ?_⟩
  have hdvd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by ring
    rw [e, ← heq, hu, mul_assoc]
    exact Dvd.intro _ rfl
  have hodd : Odd (2 ^ a + 1) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd_nat))
  exact hcop.dvd_of_dvd_mul_left hdvd
