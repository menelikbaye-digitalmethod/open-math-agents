import OMAReductions.R_OeisA2_density_one_R1

-- Reduction OeisA2.density_one.R1.H2.R1 of step OeisA2.density_one.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Counting Reduction for the Kolakoski Sequence Lower Density (`OeisA2`)

Eliminates `ℝ`, `ε > 0`, `∀ᶠ`, `Set.partialDensity`, `Set.ncard`, division, and subtraction from
`OMA.R_OeisA2_density_one_R1.H2`, reducing the asymptotic lower bound `1 / 2 - ε ≤ partialDensity`
to the pure natural-number prefix count inequality
`k * b ≤ 2 * (k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card + b)`.
-/

namespace OMA.R_OeisA2_density_one_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    k * b ≤ 2 * (k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card + b)) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in Filter.atTop,
    1 / 2 - ε ≤ ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    k * b ≤ 2 * (k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card + b)

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA2_density_one_R1_H2_R1
