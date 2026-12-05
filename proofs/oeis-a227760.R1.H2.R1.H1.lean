import OMAReductions.R_oeis_a227760_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! Reduce `σ(s) = s + n` modulo a prime `p ∣ s = σ(n)`, using `σ(p^e) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_oeis_a227760_R1_H2_R1.H1 := by
  intro n p hn _ hp hps hne heq
  apply hne
  set s := sigma 1 n with hs
  have hs0 : 0 < s := by
    rw [hs, sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  set M := s / p ^ s.factorization p with hM
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ s.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (s.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 s = sigma 1 M + p * (X * sigma 1 M) := by
    rw [← (Nat.ordProj_mul_ordCompl_eq_self s p), isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hs0.ne').pow_left _), hX]
    ring
  obtain ⟨c, hc⟩ := hps
  have e : sigma 1 M + p * (X * sigma 1 M) = p * c + n := by rw [← hG, heq, hc]
  have h2 : (p * c + n) % p = n % p := by rw [add_comm]; exact Nat.add_mul_mod_self_left _ _ _
  rw [← (Nat.add_mul_mod_self_left _ _ _), e, h2]
