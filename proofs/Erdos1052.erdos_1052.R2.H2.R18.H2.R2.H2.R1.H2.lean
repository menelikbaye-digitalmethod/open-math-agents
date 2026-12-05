import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R18.H2.R2.H2.R1.H2
-- Credit: @grigiq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1.H2 := by
  intro m a hm ha
  show (∏ q ∈ (2 ^ a * m).primeFactors, (1 + q ^ (2 ^ a * m).factorization q)) = _
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 : ¬ 2 ∣ m := by rintro ⟨k, rfl⟩; exact Nat.not_even_iff_odd.2 hm (even_two_mul k)
  have hpf : (2 ^ a * m).primeFactors = insert 2 m.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hm0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    rfl
  have hn : 2 ∉ m.primeFactors := fun h => h2 (Nat.dvd_of_mem_primeFactors h)
  have hf : ∀ q, (2 ^ a * m).factorization q = (if q = 2 then a else 0) + m.factorization q := by
    intro q
    rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_apply]
    by_cases hq : q = 2 <;> simp [hq, eq_comm]
  rw [hpf, Finset.prod_insert hn, hf, Nat.factorization_eq_zero_of_not_dvd h2]
  simp only [if_true, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have : q ≠ 2 := fun e => hn (e ▸ hq)
  rw [hf, if_neg this, zero_add]
