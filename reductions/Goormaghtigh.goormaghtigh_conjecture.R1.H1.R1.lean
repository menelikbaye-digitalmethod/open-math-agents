import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1 of step Goormaghtigh.goormaghtigh_conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# Closed-Form Odd-Exponent Diophantine Reduction of Goormaghtigh's Cubic Branch (`Goormaghtigh`)

Unfolds `Goormaghtigh.repunit` in `OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H1`, rules out
`n = 3` by strict monotonicity of `x ↦ x ^ 2 + x + 1`, writes `n = 2 * k + 5` to eliminate
`3 ≤ n` and `Odd n`, deduces `y < x` from the first four terms of `repunit y n`, and multiplies by
`y - 1` to obtain the pure polynomial-exponential equation
`(x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 5) → x = 5 ∨ x = 90`.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

def H1 : Prop :=
  (∀ x y k : ℕ, 2 ≤ y → y < x →
    (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 5) → x = 5 ∨ x = 90) →
  (∀ x y n : ℕ, 2 ≤ x → 2 ≤ y → x ≠ y → 3 ≤ n → Odd n →
    Goormaghtigh.repunit x 3 = Goormaghtigh.repunit y n →
      Goormaghtigh.repunit x 3 = 31 ∨ Goormaghtigh.repunit x 3 = 8191)

def H2 : Prop :=
  ∀ x y k : ℕ, 2 ≤ y → y < x →
    (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 5) → x = 5 ∨ x = 90

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1
