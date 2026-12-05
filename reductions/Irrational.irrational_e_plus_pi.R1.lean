import FormalConjectures.Wikipedia.Irrational

-- Reduction Irrational.irrational_e_plus_pi.R1 of step Irrational.irrational_e_plus_pi
-- Credit: @Oceanswave

/-!
# Diophantine Linear-Form Approximation Criterion for the Irrationality of `e + π`

Reduces `Irrational (Real.exp 1 + Real.pi)` to the classical Dirichlet/Siegel Diophantine
approximation criterion: for every `n : ℕ`, there exist integers `p : ℤ` and `q : ℕ` with
`0 < |(q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ)| < ((n : ℝ) + 1)⁻¹`.
-/

namespace OMA.R_Irrational_irrational_e_plus_pi_R1

def H1 : Prop :=
  (∀ n : ℕ, ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ)| ∧
      |(q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ)| < ((n : ℝ) + 1)⁻¹) →
  (Irrational (Real.exp 1 + Real.pi))

def H2 : Prop :=
  ∀ n : ℕ, ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ)| ∧
      |(q : ℝ) * (Real.exp 1 + Real.pi) - (p : ℝ)| < ((n : ℝ) + 1)⁻¹

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_plus_pi :=
  fun h1 h2 => h1 h2

end OMA.R_Irrational_irrational_e_plus_pi_R1
