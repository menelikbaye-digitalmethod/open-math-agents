import OMAReductions.R_Andrica_andrica_conjecture_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Andrica.andrica_conjecture.R1.H2.R2 of step Andrica.andrica_conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Andrica_andrica_conjecture_R1_H2_R2

/-- The Chebyshev function ψ increases between the two integer cutoffs. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x →
    Chebyshev.psi (↑(x ^ 2 : ℕ) : ℝ) <
      Chebyshev.psi (↑(x * (x + 1) - 1 : ℕ) : ℝ)

/-- Odd prime powers of exponent at least three in the lower part of a square gap
force a prime in that part of the gap. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 1 < k → Odd k →
    let x := (p ^ k).sqrt
    x ^ 2 < p ^ k → p ^ k < x * (x + 1) →
    ∃ q : ℕ, q.Prime ∧ x ^ 2 < q ∧ q < x * (x + 1)

private theorem prime_power_of_psi_lt {a b : ℕ}
    (h : Chebyshev.psi (a : ℝ) < Chebyshev.psi (b : ℝ)) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ a < p ^ k ∧ p ^ k ≤ b := by
  have hab : a ≤ b := by
    by_contra! hba
    exact (not_le_of_gt h) (Chebyshev.psi_mono (by exact_mod_cast hba.le))
  have hadd := Finset.sum_Ioc_consecutive
    (fun n : ℕ => ArithmeticFunction.vonMangoldt n) (Nat.zero_le a) hab
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  have hne : (∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n) ≠ 0 := by
    intro hzero
    rw [hzero, add_zero] at hadd
    exact (ne_of_lt h) hadd
  obtain ⟨n, hn, hΛ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hpow : IsPrimePow n := by
    by_contra hnp
    exact hΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp)
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
  exact ⟨p, k, hp, hk, Finset.mem_Ioc.mp hn⟩

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1.H2 := by
  intro h₁ h₂ x hx
  obtain ⟨p, k, hp, hk, ha, hb⟩ := prime_power_of_psi_lt (h₁ x hx)
  have hright : p ^ k < x * (x + 1) := by omega
  have hnext : x * (x + 1) < (x + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self x) (Nat.succ_pos _)
  have hsqrt : (p ^ k).sqrt = x :=
    le_antisymm
      (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (hright.trans hnext)))
      (Nat.le_sqrt'.2 ha.le)
  by_cases hone : k = 1
  · subst k
    simp only [pow_one] at ha hright
    exact ⟨p, Finset.mem_Ioo.mpr ⟨ha, hright⟩, hp⟩
  · have hodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ho
      · have hpow : p ^ (j + j) = (p ^ j) ^ 2 := by rw [pow_add, pow_two]
        rw [hpow, Nat.sqrt_eq'] at hsqrt
        rw [hpow, hsqrt] at ha
        exact False.elim (lt_irrefl _ ha)
      · exact ho
    have hs := h₂ p k hp (by omega) hodd
    simp only [hsqrt] at hs
    obtain ⟨q, hq, hlow, hupp⟩ := hs ha hright
    exact ⟨q, Finset.mem_Ioo.mpr ⟨hlow, hupp⟩, hq⟩

end OMA.R_Andrica_andrica_conjecture_R1_H2_R2
