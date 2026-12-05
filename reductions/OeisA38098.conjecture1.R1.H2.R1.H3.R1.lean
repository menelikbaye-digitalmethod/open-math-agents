import OMAReductions.R_OeisA38098_conjecture1_R1_H2_R1

namespace OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1

open Real

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ x : ℝ, 599 ≤ x → x ≤ 30000 → |Chebyshev.theta x - x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2))

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ x : ℝ, 2657 ≤ x → x ≤ 400000 → |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Real.logIntegral x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x))

theorem main : H1 → H2 → H3 → OMA.R_OeisA38098_conjecture1_R1_H2_R1.H3 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1
