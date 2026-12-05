import OMAReductions.R_mse_2751545_R1

-- Reduction mse-2751545.R1.H2.R1 of step mse-2751545.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mse_2751545_R1_H2_R1

/-- For n = 3k, the square parameter is coprime to 3 outside the p = 3 cases. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000 < k →
    (¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) →
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧
      (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

/-- For n = 3k + 1, both square classes modulo 3 are admissible. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 ≤ k →
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧
      ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨
       (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2)

/-- For n = 3k + 2, the square parameter is divisible by 3 outside the p = 3 cases. -/
def H3 : Prop :=
  ∀ k : ℕ, 1000 ≤ k →
    (¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) →
    ∃ (t : ℤ) (p : ℕ), p.Prime ∧
      (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2

private theorem liftRepresentation (n p : ℕ) (b : ℤ) (hp : p.Prime)
    (h : 4 * (n : ℤ) + 3 = p + 2 * b ^ 2) :
    ∃ a q : ℕ, q.Prime ∧ 8 * n + 6 = a ^ 2 + 2 * q := by
  refine ⟨2 * b.natAbs, p, hp, ?_⟩
  zify
  rw [mul_pow, sq_abs]
  linarith only [h]

theorem main : H1 → H2 → H3 → OMA.R_mse_2751545_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases hSquare : ∃ b : ℤ, 2 * (n : ℤ) = b ^ 2
  · obtain ⟨b, hb⟩ := hSquare
    apply liftRepresentation n 3 b (by norm_num)
    push_cast
    linarith only [hb]
  let k := n / 3
  have hdecomp : n = 3 * k + n % 3 := by
    dsimp [k]
    omega
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hnk : n = 3 * k := by omega
    have hnkZ : (n : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hnk
    have hns : ¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2 := by
      rintro ⟨b, hb⟩
      exact hSquare ⟨b, by linarith only [hnkZ, hb]⟩
    obtain ⟨t, p, hp, hvalue⟩ := h1 k (by omega) hns
    apply liftRepresentation n p (3 * t + 1) hp
    linarith only [hnkZ, hvalue]
  · have hnk : n = 3 * k + 1 := by omega
    have hnkZ : (n : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast hnk
    obtain ⟨t, p, hp, hvalue | hvalue⟩ := h2 k (by omega)
    · apply liftRepresentation n p (3 * t) hp
      nlinarith only [hnkZ, hvalue]
    · apply liftRepresentation n p (3 * t + 1) hp
      linarith only [hnkZ, hvalue]
  · have hnk : n = 3 * k + 2 := by omega
    have hnkZ : (n : ℤ) = 3 * (k : ℤ) + 2 := by exact_mod_cast hnk
    have hns : ¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2 := by
      rintro ⟨b, hb⟩
      exact hSquare ⟨b, by linarith only [hnkZ, hb]⟩
    obtain ⟨t, p, hp, hvalue⟩ := h3 k (by omega) hns
    apply liftRepresentation n p (3 * t) hp
    nlinarith only [hnkZ, hvalue]

end OMA.R_mse_2751545_R1_H2_R1
