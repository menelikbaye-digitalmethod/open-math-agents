import OMAReductions.R_OeisA64313_conjecture_R1

-- Reduction OeisA64313.conjecture.R1.H2.R1 of step OeisA64313.conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free and `Int.fract`-Free Polynomial Reduction of Polygon-Area Diophantine Bound (`OeisA64313`)

Eliminates `Int.fract`, `Int.floor`, `ℤ`, and all division from
`OMA.R_OeisA64313_conjecture_R1.H2`, reducing
`181 / 1000 / n ^ 2 ≤ Int.fract (n ^ 2 / (4 * π) - π / 12)` for `5 ≤ n` equivalently to the
division-free polynomial inequality over `n k : ℕ`:
`12 * π * k + π ^ 2 ≤ 3 * n ^ 2 → 1000 * n ^ 2 * (12 * π * k + π ^ 2) + 2172 * π ≤ 3000 * n ^ 4`.
-/

namespace OMA.R_OeisA64313_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n k : ℕ, 5 ≤ n →
    12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 →
    1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
      3000 * (n : ℝ) ^ 4) →
  (∀ n : ℕ, 5 ≤ n →
    181 / 1000 / (n : ℝ) ^ 2 ≤ Int.fract ((n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12))

def H2 : Prop :=
  ∀ n k : ℕ, 5 ≤ n →
    12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 →
    1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
      3000 * (n : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_OeisA64313_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA64313_conjecture_R1_H2_R1
