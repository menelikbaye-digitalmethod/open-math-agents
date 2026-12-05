import FormalConjectures.GreensOpenProblems.«32»

/-!
# Reduction of Green32.green_32.variants.log_regime

Separates the main gap-dilate conjecture in the `10 * log p` regime (`H1`)
from the elementary asymptotic bounds `100 < ω p < p` (`H2`).
-/

-- Reduction Green32.green_32.variants.log_regime.R1
-- Credit: @UCHAkerman

namespace OMA.R_Green32_green_32_variants_log_regime_R1

open Asymptotics Filter
open scoped Pointwise

def H1 : Prop :=
  ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p ↦ 10 * Real.log p) →
    ∀ᶠ p in atTop, p.Prime →
      ∀ A : Finset (ZMod p), A.card = ⌊ω p⌋₊ →
      ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) ⌊100 * (p : ℝ) / ω p⌋₊

def H2 : Prop :=
  ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p : ℕ ↦ 10 * Real.log p) →
    ∀ᶠ p : ℕ in atTop, 100 < ω p ∧ ω p < (p : ℝ)

theorem main : H1 → H2 → type_of% @Green32.green_32.variants.log_regime := by
  intro h1 h2 ω hω
  filter_upwards [h1 ω hω, h2 ω hω] with p hp1 hp2 hpPrime
  exact ⟨hp2.1, hp2.2, hp1 hpPrime⟩

end OMA.R_Green32_green_32_variants_log_regime_R1
