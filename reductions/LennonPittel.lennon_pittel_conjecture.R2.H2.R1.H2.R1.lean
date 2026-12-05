import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1

-- Reduction LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H2.R1 of step LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Logarithm Second-Moment Reduction of Lennon–Pittel (`LennonPittel`)

Eliminates the real constant `K : ℝ` and `Real.log` from the 2nd-level second-moment step
`OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1.H2`, reducing the `(n log n) ^ 2` bound
equivalently to an integer constant `K : ℕ` with `Nat.log 2 (n + 2)`.
-/

namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1

def H1 : Prop :=
  (∃ K : ℕ, ∀ n : ℕ,
    ∫ p, (StableMarriage.numStableMatchings p : ℝ) ^ 2 ∂(StableMarriage.uniformProfile n).toMeasure ≤
      (K : ℝ) * (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2) →
  (∃ K : ℝ, ∀ n : ℕ,
    ∫ p, (StableMarriage.numStableMatchings p : ℝ) ^ 2 ∂(StableMarriage.uniformProfile n).toMeasure ≤
      K * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2)

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    ∫ p, (StableMarriage.numStableMatchings p : ℝ) ^ 2 ∂(StableMarriage.uniformProfile n).toMeasure ≤
      (K : ℝ) * (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1
