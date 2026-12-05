import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! `σ(p^e) ≡ 1 (mod p)` and `σ` is multiplicative, so `σ(u) ≡ σ(w^2) (mod p)`; `p ∣ u` since `e ≥ 1`. -/

theorem OMA.solution : OMA.R_oeis_a191363_R1_H1_R1_H2_R1.H1 := by
  intro u p e w _ _ _ hp _ he hpw hu hne h
  have hcop : Nat.Coprime (p ^ e) (w ^ 2) := Nat.Coprime.pow e 2 hpw
  obtain ⟨X, hX0⟩ : ∃ X, sigma 1 (p ^ e) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range e, p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hX : sigma 1 u = sigma 1 (w ^ 2) + p * (X * sigma 1 (w ^ 2)) := by
    rw [hu, isMultiplicative_sigma.map_mul_of_coprime hcop, hX0]
    ring
  have hpu : p ∣ u := by
    rw [hu]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  have hl : (sigma 1 u + 2) % p = 0 := by
    obtain ⟨c, hc⟩ := hpu
    rw [h, hc, show 2 * (p * c) = p * (2 * c) by ring, Nat.mul_mod_right]
  rw [hX, show sigma 1 (w ^ 2) + p * (X * sigma 1 (w ^ 2)) + 2 =
      sigma 1 (w ^ 2) + 2 + p * (X * sigma 1 (w ^ 2)) by ring, Nat.add_mul_mod_self_left] at hl
  exact hne hl
