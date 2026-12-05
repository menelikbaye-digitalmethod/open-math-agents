import OMAReductions.R_oeis_a064807_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! `σ` is multiplicative and `σ(p^e) = 1 + p (1 + ⋯ + p^(e-1)) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_oeis_a064807_R1_H2_R1.H1 := by
  intro n p hN0 hd _ _ hp hpn hnd
  exfalso
  apply hnd
  set M := n / p ^ (n).factorization p with hM
  have hcop : Nat.Coprime (p ^ (n).factorization p) M :=
    (Nat.coprime_ordCompl hp hN0.ne').pow_left _
  have hsplit : p ^ (n).factorization p * M = n := Nat.ordProj_mul_ordCompl_eq_self _ p
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ (n).factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range ((n).factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 (n) = sigma 1 M + p * (X * sigma 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h2 : p ∣ sigma 1 n := hpn.trans hd
  rw [hG] at h2
  exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h2
