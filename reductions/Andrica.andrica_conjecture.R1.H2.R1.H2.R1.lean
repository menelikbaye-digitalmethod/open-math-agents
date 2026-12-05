import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

/-!
An interval with positive von Mangoldt weight contains a prime power.
A local prime-gap bound handles the case of a composite prime power.
-/

-- Reduction Andrica.andrica_conjecture.R1.H2.R1.H2.R1 of step Andrica.andrica_conjecture.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1

/-- Positive von Mangoldt weight in each of the short intervals. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x →
    0 < ∑ n ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), ArithmeticFunction.vonMangoldt n

/-- A local bound on gaps around large nonsquare composite prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ^ 2 < n → IsPrimePow n → ¬ n.Prime → ¬ IsSquare n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ q - p < n.sqrt

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H2 := by
  intro hWeight hGap x hx
  obtain ⟨n, hn, hnonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hWeight x hx).ne'
  by_cases hprime : n.Prime
  · exact ⟨n, hn, hprime⟩
  have hnBounds := Finset.mem_Ioo.mp hn
  have hsqrt : n.sqrt = x := by
    apply Nat.le_antisymm
    · have hnext : x * (x + 1) ≤ (x + 1) * (x + 1) :=
        Nat.mul_le_mul_right (x + 1) (Nat.le_succ x)
      have : n.sqrt < x + 1 := Nat.sqrt_lt.mpr (hnBounds.2.trans_le hnext)
      omega
    · exact Nat.le_sqrt.mpr (by simpa only [pow_two] using hnBounds.1.le)
  have hNotSquare : ¬IsSquare n := by
    rintro ⟨a, rfl⟩
    rw [Nat.sqrt_eq] at hsqrt
    subst a
    exact (lt_irrefl _) (by simpa only [pow_two] using hnBounds.1)
  have hlarge : 1000 ^ 2 < n := by
    have hsquares : (1000 : ℕ) * 1000 < x * x := Nat.mul_self_lt_mul_self_iff.mpr hx
    simpa only [pow_two] using hsquares.trans (by simpa only [pow_two] using hnBounds.1)
  obtain ⟨p, q, hp, hq, hpn, hnq, hgap⟩ :=
    hGap n hlarge (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnonzero) hprime hNotSquare
  have hwidth : x * (x + 1) = x ^ 2 + x := by ring
  have hmem : p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)) ∨
      q ∈ Finset.Ioo (x ^ 2) (x * (x + 1)) := by
    simp only [Finset.mem_Ioo]
    omega
  rcases hmem with hpMem | hqMem
  · exact ⟨p, hpMem, hp⟩
  · exact ⟨q, hqMem, hq⟩

end OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1
