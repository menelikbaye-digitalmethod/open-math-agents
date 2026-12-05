import OMAReductions.R_OeisA76495_conjecture_R2_H2_R1
import Mathlib

open ArithmeticFunction

/-! `σ(p^e) ≡ 1 (mod p)` and `σ` is multiplicative, so `σ(n) ≡ σ(n / p^{v_p(n)}) (mod p)`. -/

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H2_R1.H1 := by
  intro n p _ _ _ hp hpn hne h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  set m := n / p ^ n.factorization p with hm
  have hcop : Nat.Coprime (p ^ n.factorization p) m :=
    (Nat.coprime_ordCompl hp hn.ne').pow_left _
  have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ n.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (n.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 n = sigma 1 m + p * (X * sigma 1 m) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h1 : sigma 1 n % p = 5 % p := by
    have e := Nat.div_add_mod (sigma 1 n) n
    rw [h] at e
    obtain ⟨c, hc⟩ := hpn
    rw [← e, hc, mul_assoc]
    first
      | exact Nat.mul_add_mod _ _ _
      | simp [Nat.add_mod, Nat.mul_mod_right]
  have h2 : sigma 1 n % p = sigma 1 m % p := by
    rw [hG, Nat.add_mul_mod_self_left]
  exact hne (h2 ▸ h1)
