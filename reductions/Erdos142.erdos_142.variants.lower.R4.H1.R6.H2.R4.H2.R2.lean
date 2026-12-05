import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4
import Mathlib

/-!
# Weighted summability of dyadic densities from a polynomial decay rate

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H2` (for every `k ≥ 4` some `ε > 0`
with `∑ j ^ ε * r k (2 ^ j) / 2 ^ j < ∞`) to:

1. `H1` (comparison with a `p`-series): if `f ≥ 0` and eventually `f j ≤ C / j ^ (1 + 2 ε)`
   with `ε > 0`, then `∑ j ^ ε * f j` converges, being eventually dominated by
   `C / j ^ (1 + ε)`.
2. `H2` (the decay rate): for every `k ≥ 4` there are `ε > 0` and `C` with
   `r k (2 ^ j) / 2 ^ j ≤ C / j ^ (1 + 2 ε)` for all large `j`.

`main` applies `H1` to the dyadic densities `r k (2 ^ j) / 2 ^ j`, which are nonnegative.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2

open Erdos142 Filter Real

/-- Comparison with the `p`-series `∑ j ^ (-(1 + ε))`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (ε C : ℝ), 0 < ε → (∀ j, 0 ≤ f j) →
    (∀ᶠ j : ℕ in atTop, f j ≤ C / (j : ℝ) ^ (1 + 2 * ε)) →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * f j)

/-- Polynomial decay of the dyadic densities. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε C : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ C / (j : ℝ) ^ (1 + 2 * ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4.H2 := by
  intro h1 h2 k hk
  obtain ⟨ε, C, hε, hev⟩ := h2 k hk
  exact ⟨ε, hε, h1 _ ε C hε (fun j => by positivity) hev⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2
