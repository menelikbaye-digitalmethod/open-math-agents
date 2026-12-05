import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! Reduce `σ(b) = k b` modulo a prime `p ∣ b`, using `σ(p^e) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R2.H1 := by
  intro b k p hb _ _ hp hpb hnd heq
  apply hnd
  have hb0 : 0 < b := by omega
  set M := b / p ^ b.factorization p with hM
  have hcop : Nat.Coprime (p ^ b.factorization p) M :=
    (Nat.coprime_ordCompl hp hb0.ne').pow_left _
  have hsplit : p ^ b.factorization p * M = b := Nat.ordProj_mul_ordCompl_eq_self b p
  obtain ⟨X, hX⟩ : ∃ X, σ 1 (p ^ b.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (b.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : σ 1 b = σ 1 M + p * (X * σ 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h2 : p ∣ σ 1 b := by rw [heq]; exact Dvd.dvd.mul_left hpb k
  rw [hG] at h2
  exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h2
