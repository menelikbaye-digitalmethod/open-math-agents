import OMAReductions.R_oeis_a281622_R1_H1_R1
import Mathlib

open ArithmeticFunction

/-! `σ` is multiplicative and `σ(p^e) = 1 + p (1 + ⋯ + p^(e-1)) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_oeis_a281622_R1_H1_R1.H1 := by
  intro n p hn hp _ hne heq
  apply hne
  have hn0 : 0 < n := hn.pos
  have hN0 : 0 < sigma 1 n := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr hn0.ne'⟩
  set M := sigma 1 n / p ^ (sigma 1 n).factorization p with hM
  have hcop : Nat.Coprime (p ^ (sigma 1 n).factorization p) M :=
    (Nat.coprime_ordCompl hp hN0.ne').pow_left _
  have hsplit : p ^ (sigma 1 n).factorization p * M = sigma 1 n := Nat.ordProj_mul_ordCompl_eq_self _ p
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ (sigma 1 n).factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range ((sigma 1 n).factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 (sigma 1 n) = sigma 1 M + p * (X * sigma 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have e : sigma 1 M + p * (X * sigma 1 M) = 2 * n := by rw [← hG, heq]
  rw [← e, Nat.add_mul_mod_self_left]
