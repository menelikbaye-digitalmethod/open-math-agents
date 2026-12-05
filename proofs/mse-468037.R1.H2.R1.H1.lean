import OMAReductions.R_mse_468037_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! Reduce `σ(N) = 2N` modulo `101`, using `σ(101^e) ≡ 1 (mod 101)`. -/

theorem OMA.solution : OMA.R_mse_468037_R1_H2_R1.H1 := by
  intro N q k m _ hP _ _ _ _ _ h101 hnd
  apply hnd
  have hp : Nat.Prime 101 := by norm_num
  have hN0 : 0 < N := hP.2
  have hσ : sigma 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN0).mp hP
  set M := N / 101 ^ N.factorization 101 with hM
  have hcop : Nat.Coprime (101 ^ N.factorization 101) M :=
    (Nat.coprime_ordCompl hp hN0.ne').pow_left _
  have hsplit : 101 ^ N.factorization 101 * M = N := Nat.ordProj_mul_ordCompl_eq_self N 101
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (101 ^ N.factorization 101) = 1 + 101 * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (N.factorization 101), 101 ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 N = sigma 1 M + 101 * (X * sigma 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h2 : 101 ∣ sigma 1 N := by rw [hσ]; exact Dvd.dvd.mul_left h101 2
  rw [hG] at h2
  exact (Nat.dvd_add_left (dvd_mul_right 101 _)).mp h2
