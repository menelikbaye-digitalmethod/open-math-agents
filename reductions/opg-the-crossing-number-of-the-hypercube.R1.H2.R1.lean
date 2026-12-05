import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1

-- Reduction opg-the-crossing-number-of-the-hypercube.R1.H2.R1 of step opg-the-crossing-number-of-the-hypercube.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reduction of the Hypercube Crossing Number Lower Bound (`opg-the-crossing-number-of-the-hypercube`)

Eliminates `ℝ`, `ε > 0`, `∀ᶠ`, division, and subtraction from
`OMA.R_opg_the_crossing_number_of_the_hypercube_R1.H2`, reducing the asymptotic lower bound
`(5 / 32 - ε) * 4 ^ d ≤ cr(Q_d)` to the pure natural-number inequality
`5 * k * 4 ^ d ≤ 32 * (k * cr (hypercube d) + 4 ^ d)`.
-/

namespace OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1

open Filter OMA.S_opg_the_crossing_number_of_the_hypercube

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    5 * k * 4 ^ d ≤ 32 * (k * cr (hypercube d) + 4 ^ d)) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (5 / 32 - ε) * 4 ^ d ≤ (cr (hypercube d) : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    5 * k * 4 ^ d ≤ 32 * (k * cr (hypercube d) + 4 ^ d)

theorem main : H1 → H2 → OMA.R_opg_the_crossing_number_of_the_hypercube_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1
