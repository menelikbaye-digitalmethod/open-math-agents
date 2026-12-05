import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! `σ(p^e w^2) = σ(p^e) σ(w^2)` with `σ(p^e) ≡ 1 (mod p)`, and `σ(u) = u + b ≡ b (mod p)`. -/

theorem OMA.solution : OMA.R_oeis_a191363_R1_H2_R1_H2_R1.H1 := by
  intro a u b p e w _ _ _ _ _ _ _ hp _ _ he hpw hu hne h
  have hcop : Nat.Coprime (p ^ e) (w ^ 2) := Nat.Coprime.pow e 2 hpw
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ e) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range e, p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 u = sigma 1 (w ^ 2) + p * (X * sigma 1 (w ^ 2)) := by
    rw [hu, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h1 : sigma 1 u % p = b % p := by
    rw [h, hu]
    obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ, mul_comm (p ^ t) p, mul_assoc]
    first
      | exact Nat.mul_add_mod _ _ _
      | simp [Nat.add_mod, Nat.mul_mod_right]
  have h2 : sigma 1 u % p = sigma 1 (w ^ 2) % p := by
    rw [hG, Nat.add_mul_mod_self_left]
  exact hne (h2 ▸ h1)
