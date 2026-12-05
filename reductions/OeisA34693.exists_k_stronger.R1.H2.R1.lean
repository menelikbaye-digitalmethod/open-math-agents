import OMAReductions.R_OeisA34693_exists_k_stronger_R1

-- Reduction OeisA34693.exists_k_stronger.R1.H2.R1 of step OeisA34693.exists_k_stronger.R1.H2
-- Credit: @Alewawa

/-!
# Reduction to even moduli
For odd `m > 200000`, every prime `m * k + 1` is also `1` modulo `2 * m`.
The bounds on shifted coefficients are strict integer inequalities.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1

/-- The short bound for twice an odd modulus above 200000. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 200000 < m →
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

/-- The finite range where only the doubled odd modulus exceeds 200000. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 100000 < m → m ≤ 200000 →
    ∃ j : ℕ, j ^ 4 < (2 * m) ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

/-- The moduli divisible by four. -/
def H3 : Prop :=
  ∀ m : ℕ, 50000 < m →
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime

private theorem cast_succ_lt_of_pow_lt {n j : ℕ} (h : j ^ 4 < n ^ 3) :
    ((j + 1 : ℕ) : ℝ) < 1 + (Real.nthRoot 4 (n : ℝ)) ^ 3 := by
  have hroot : Real.nthRoot 4 (n : ℝ) ^ 4 = (n : ℝ) :=
    Real.pow_nthRoot _ (Or.inl ⟨by decide, by positivity⟩)
  have hnonneg : 0 ≤ Real.nthRoot 4 (n : ℝ) := by
    rw [Real.nthRoot, if_pos (by decide : Even (4 : ℕ))]
    positivity
  have hpow : (j : ℝ) ^ 4 < ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 := by
    rw [← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, hroot]
    exact_mod_cast h
  have hlt := lt_of_pow_lt_pow_left₀ 4 (pow_nonneg hnonneg 3) hpow
  push_cast
  linarith

theorem main : H1 → H2 → H3 → OMA.R_OeisA34693_exists_k_stronger_R1.H2 := by
  intro h1 h2 h3 n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd m with hme | hmo
    · obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hme
      have hm : 2 * (2 * a) = 4 * a := by omega
      rw [hm] at hn ⊢
      obtain ⟨j, hj, hp⟩ := h3 a (by omega)
      exact ⟨j + 1, cast_succ_lt_of_pow_lt hj, hp⟩
    · by_cases hm : 200000 < m
      · obtain ⟨j, hj, hp⟩ := h1 m hmo hm
        have hj' : j ^ 4 ≤ (2 * j + 1) ^ 4 :=
          pow_le_pow_left₀ (Nat.zero_le j) (by omega) 4
        have hm' : m ^ 3 ≤ (2 * m) ^ 3 :=
          pow_le_pow_left₀ (Nat.zero_le m) (by omega) 3
        have hb := lt_of_le_of_lt hj' (lt_of_lt_of_le hj hm')
        exact ⟨j + 1, cast_succ_lt_of_pow_lt hb, hp⟩
      · obtain ⟨j, hj, hp⟩ := h2 m hmo (by omega) (by omega)
        exact ⟨j + 1, cast_succ_lt_of_pow_lt hj, hp⟩
  · obtain ⟨j, hj, hp⟩ := h1 n ho hn
    refine ⟨(2 * j + 1) + 1, cast_succ_lt_of_pow_lt hj, ?_⟩
    convert hp using 1
    ring

end OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1
