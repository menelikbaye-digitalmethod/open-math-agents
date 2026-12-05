import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1

-- Reduction EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H2.R1
-- of step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reduction of Goldfeld's Rank-≥2 Negative-Twist Density Zero Step

Eliminates `Filter.Tendsto`, `𝓝 0`, `ℝ`, and division from
`OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1.H2`,
reducing the vanishing density of negative quadratic twists of rank at least 2 to the exact
natural-number bound `k * ncard ≤ H` for every `k ≥ 1` and all sufficiently large `H`.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1

open EllipticCurveRank Filter Topology

def H1 : Prop :=
  (∀ E : RatEllipticCurve, ∀ k : ℕ, 1 ≤ k →
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      k * {d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard ≤ H) →
  (∀ E : RatEllipticCurve,
    atTop.Tendsto
      (fun H : ℕ ↦ ({d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard / (H : ℝ)))
      (𝓝 0))

def H2 : Prop :=
  ∀ E : RatEllipticCurve, ∀ k : ℕ, 1 ≤ k →
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      k * {d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard ≤ H

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1
