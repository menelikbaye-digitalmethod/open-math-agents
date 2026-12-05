import OMAReductions.R_oeis_a237721_R1

-- Reduction oeis-a237721.R1.H1.R1 of step oeis-a237721.R1.H1
-- Credit: @Oceanswave

/-!
# Polynomial-Form Reduction of Schoenfeld's Chebyshev Estimate (`oeis-a237721`)

Eliminates `Real.sqrt`, absolute value, and division by `8 * Real.pi` from
`OMA.R_oeis_a237721_R1.H1`, reducing
`|Chebyshev.psi z - z| < Real.sqrt z * (Real.log z) ^ 2 / (8 * Real.pi)` equivalently to the
squared polynomial inequality
`64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4` for `73.2 ≤ z`.
-/

namespace OMA.R_oeis_a237721_R1_H1_R1

def H1 : Prop :=
  (∀ z : ℝ, 73.2 ≤ z →
    64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4) →
  (∀ z : ℝ, 73.2 ≤ z →
    |Chebyshev.psi z - z| < Real.sqrt z * (Real.log z) ^ 2 / (8 * Real.pi))

def H2 : Prop :=
  ∀ z : ℝ, 73.2 ≤ z →
    64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a237721_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a237721_R1_H1_R1
