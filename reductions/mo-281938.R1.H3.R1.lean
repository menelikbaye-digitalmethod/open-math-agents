import OMAReductions.R_mo_281938_R1

-- Reduction mo-281938.R1.H3.R1 of step mo-281938.R1.H3
-- Credit: @Oceanswave

/-!
# Logarithmic Cross-Product Reduction for Superior Highly Composite Ratios (`mo-281938`)

Eliminates the irrational exponent `ε : ℝ`, `Real.rpow`, and `Irrational ε` from
`OMA.R_mo_281938_R1.H3`, reducing the simultaneous threshold equation `p ^ ε = (a + 1) / a` and
`q ^ ε = (b + 1) / b` to the direct logarithmic independence statement
`Real.log ((a + 1) / a) * Real.log q ≠ Real.log ((b + 1) / b) * Real.log p`.
-/

namespace OMA.R_mo_281938_R1_H3_R1

def H1 : Prop :=
  (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ¬ (p = 2 ∧ a = 1) → ¬ (q = 2 ∧ b = 1) →
    Real.log (((a : ℝ) + 1) / (a : ℝ)) * Real.log (q : ℝ) ≠
      Real.log (((b : ℝ) + 1) / (b : ℝ)) * Real.log (p : ℝ)) →
  (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ))

def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ¬ (p = 2 ∧ a = 1) → ¬ (q = 2 ∧ b = 1) →
    Real.log (((a : ℝ) + 1) / (a : ℝ)) * Real.log (q : ℝ) ≠
      Real.log (((b : ℝ) + 1) / (b : ℝ)) * Real.log (p : ℝ)

theorem main : H1 → H2 → OMA.R_mo_281938_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_281938_R1_H3_R1
