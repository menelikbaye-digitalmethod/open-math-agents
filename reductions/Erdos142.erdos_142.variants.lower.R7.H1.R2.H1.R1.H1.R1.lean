import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1

open Erdos142 Real

/-- Polynomially weighted partial sums of the extremal densities, with
controlled growth in the moment order. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B b : ℝ, 0 < B ∧ 1 < b ∧ ∀ m J : ℕ,
    (∑ j ∈ Finset.range (J + 1), (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j *
      exp ((m : ℝ) * log (j + 1 : ℝ))) ≤ exp (B * (m + 1 : ℝ) ^ b)

/-- Discrete optimization of the exponential moment estimate, allowing
a constant factor for rounding the optimizing moment down to an integer. -/
def H2 : Prop :=
  ∀ B b : ℝ, 0 < B → 1 < b → ∃ C c a : ℝ, 0 < c ∧ 1 < a ∧
    ∀ x : ℝ, 0 ≤ x → ∃ m : ℕ,
      exp (B * (m + 1 : ℝ) ^ b) ≤ C * exp (-c * x ^ a) * exp ((m : ℝ) * x)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1.H1 := by
  intro hm ho k hk
  obtain ⟨B, b, hB, hb, hsum⟩ := hm k hk
  obtain ⟨C, c, a, hc, ha, hopt⟩ := ho B b hB hb
  refine ⟨C, c, a, hc, ha, ?_⟩
  intro j
  obtain ⟨m, h⟩ := hopt (log (j + 1 : ℝ)) (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  apply le_of_mul_le_mul_right _ (exp_pos ((m : ℝ) * log (j + 1 : ℝ)))
  apply le_trans _ ((hsum m j).trans h)
  apply Finset.single_le_sum (f := fun i : ℕ => (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i *
    exp ((m : ℝ) * log (i + 1 : ℝ)))
  · intro i hi
    positivity
  · simp

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1
