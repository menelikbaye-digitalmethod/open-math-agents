import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2

open Erdos142

/-- A dyadic density threshold form of the quasipolynomial progression bound.
For fixed length, a polynomial in the log inverse density suffices
as the exponent of the interval length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ d t : ℕ, (d + C) ^ C ≤ t →
    r k (2 ^ t) * 2 ^ d ≤ 2 ^ t

/-- Exponential growth eventually dominates every shifted power
of the linear density exponent. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, (3 * m + C) ^ C ≤ 2 ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1.H1 := by
  intro threshold growth k hk _
  obtain ⟨C, hC⟩ := threshold k hk
  obtain ⟨m₀, hm₀⟩ := growth C
  refine ⟨m₀, fun m hm => ?_⟩
  simpa only [Nat.mul_comm 3 m, pow_mul] using hC (3 * m) (2 ^ m) (hm₀ m hm)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2
