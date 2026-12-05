import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3
import Mathlib

/-!
# Weighted summability along the scales `2 ^ (2 ^ m)` from a geometric decay rate

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3.H2` (for every `k ≥ 3` some `ε > 0`
with `∑ 2 ^ ((1 + ε) m) * r k (2 ^ (2 ^ m)) / 2 ^ (2 ^ m) < ∞`) to:

1. `H1` (comparison with a geometric series): if `f ≥ 0` and eventually
   `f m ≤ C * 2 ^ (-(1 + 2 ε) m)` with `ε > 0`, then `∑ 2 ^ ((1 + ε) m) * f m` converges, being
   eventually dominated by `C * (2 ^ (-ε)) ^ m`.
2. `H2` (the decay rate): for every `k ≥ 3` there are `ε > 0` and `C` with
   `r k (2 ^ (2 ^ m)) / 2 ^ (2 ^ m) ≤ C * 2 ^ (-(1 + 2 ε) m)` for all large `m`.

`main` applies `H1` to the densities at the scales `2 ^ (2 ^ m)`, which are nonnegative.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1

open Erdos142 Filter Real Finset

/-- Comparison with the geometric series `∑ (2 ^ (-ε)) ^ m`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (ε C : ℝ), 0 < ε → (∀ m, 0 ≤ f m) →
    (∀ᶠ m : ℕ in atTop, f m ≤ C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))) →
    Summable (fun m : ℕ => (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * f m)

/-- Geometric decay of the densities at the scales `2 ^ (2 ^ m)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε C : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
    (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) ≤ C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨ε, C, hε, hev⟩ := h2 k hk
  exact ⟨ε, hε, h1 _ ε C hε (fun m => by positivity) hev⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1
