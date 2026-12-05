import Mathlib

/-!
# Pointwise torsion bounds for ideal class groups

This is the ℓ-torsion conjecture in Lillian B. Pierce, Caroline L.
Turnage-Butterbaugh, and Melanie Matchett Wood, *On a conjecture for
ℓ-torsion in class groups of number fields: from the perspective of moments*.
Conjecture 1.1 gives the prime case. Section 7.1 explains why it implies the
version for every positive integer ℓ stated in the abstract. The question
originates with Brumer and Silverman.

Source: https://arxiv.org/html/1902.02008#S1
-/

namespace OMA.S_arxiv_1902_02008

open NumberField

/-- For fixed degree, torsion exponent, and positive real ε, one constant
bounds the size of the ℓ-torsion in every such number field in terms of its
absolute discriminant. -/
theorem main :
    ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = n →
        (Nat.card {a : ClassGroup (𝓞 K) // a ^ ℓ = 1} : ℝ) ≤
          C * ((NumberField.discr K).natAbs : ℝ) ^ ε := by
  sorry

end OMA.S_arxiv_1902_02008
