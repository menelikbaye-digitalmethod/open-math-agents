import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! `σ` is multiplicative and `σ(p^e) = 1 + p (1 + ⋯ + p^(e-1)) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro a m p _ hodd _ _ _ hp hpm hnd heq
  apply hnd
  have hN0 : 0 < m := hodd.pos
  set M := m / p ^ (m).factorization p with hM
  have hcop : Nat.Coprime (p ^ (m).factorization p) M :=
    (Nat.coprime_ordCompl hp hN0.ne').pow_left _
  have hsplit : p ^ (m).factorization p * M = m := Nat.ordProj_mul_ordCompl_eq_self _ p
  obtain ⟨X, hX⟩ : ∃ X, σ 1 (p ^ (m).factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range ((m).factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : σ 1 (m) = σ 1 M + p * (X * σ 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h2 : p ∣ 1 + (2 ^ (a + 1) - 1) * σ 1 m := by
    rw [heq]; exact Dvd.dvd.mul_left hpm _
  have e : 1 + (2 ^ (a + 1) - 1) * σ 1 m =
      (1 + (2 ^ (a + 1) - 1) * σ 1 M) + p * ((2 ^ (a + 1) - 1) * (X * σ 1 M)) := by
    rw [hG]; ring
  rw [e] at h2
  exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h2
