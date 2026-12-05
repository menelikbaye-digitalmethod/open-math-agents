import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1

open Erdos142 Real

/-- Quasipolynomial decay in the dyadic exponent. The multiplicative
constant absorbs the finitely many scales before the asymptotic bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c a : ℝ, 0 < c ∧ 1 < a ∧ ∀ j : ℕ,
    (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤
      C * exp (-c * (log (j + 1 : ℝ)) ^ a)

/-- A superlinear power of the logarithm in the exponential gives a
summable majorant even after weighting by the index. -/
def H2 : Prop :=
  ∀ c a : ℝ, 0 < c → 1 < a →
    Summable (fun j : ℕ => (j : ℝ) * exp (-c * (log (j + 1 : ℝ)) ^ a))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2.H1 := by
  intro hbound hseries k hk
  obtain ⟨C, c, a, hc, ha, h⟩ := hbound k hk
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ ((hseries c a hc ha).mul_left C)
  intro j
  simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg j : 0 ≤ (j : ℝ))

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1
