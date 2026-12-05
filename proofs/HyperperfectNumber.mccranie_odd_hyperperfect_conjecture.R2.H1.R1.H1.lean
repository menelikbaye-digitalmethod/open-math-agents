import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1
import Mathlib

open HyperperfectNumber ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! Reduce `n = 1 + k (σ(n) - n - 1)` modulo a prime `p ∣ n`, using `σ(p^e) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1.H1 := by
  intro k n p _ _ hhyp _ _ _ _ hp hpn hnd
  exfalso
  obtain ⟨_, hn1, hn⟩ := hhyp
  have hn0 : 0 < n := by omega
  set S := ∑ d ∈ n.properDivisors, d with hS
  have hS1 : 1 ≤ S := by
    by_contra h0
    push_neg at h0
    have e : S - 1 = 0 := by omega
    rw [e, mul_zero] at hn
    omega
  have hσ : σ 1 n = S + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  set m := n / p ^ n.factorization p with hm
  have hcop : Nat.Coprime (p ^ n.factorization p) m :=
    (Nat.coprime_ordCompl hp hn0.ne').pow_left _
  have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  obtain ⟨X, hX⟩ : ∃ X, σ 1 (p ^ n.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (n.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : σ 1 n = σ 1 m + p * (X * σ 1 m) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hsplit; omega
    · exact h0
  have hσm : 1 ≤ σ 1 m := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm0.ne')
  apply hnd
  obtain ⟨c, hc⟩ := hpn
  have e1 : (n : ℤ) = 1 + k * ((S : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) hn
    push_cast [Nat.cast_sub hS1] at this
    exact this
  have e2 : ((σ 1 n : ℕ) : ℤ) = S + n := by exact_mod_cast hσ
  have e3 : ((σ 1 n : ℕ) : ℤ) = σ 1 m + p * (X * σ 1 m) := by exact_mod_cast hG
  have e4 : (n : ℤ) = p * c := by exact_mod_cast hc
  have key : ((1 + k * (σ 1 m - 1) : ℕ) : ℤ) =
      (p : ℤ) * ((c : ℤ) + k * c - k * (X * σ 1 m)) := by
    push_cast [Nat.cast_sub hσm]
    linear_combination (1 + (k : ℤ)) * e4 - e1 + (k : ℤ) * e2 - (k : ℤ) * e3
  exact Int.natCast_dvd_natCast.mp ⟨_, key⟩
