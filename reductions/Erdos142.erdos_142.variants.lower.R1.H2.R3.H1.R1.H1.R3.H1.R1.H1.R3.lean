import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1
Credit: @SSmurf

The bound for all N at least 2 follows from the eventual form of the bound (H1),
because small N are absorbed into the constant (H2). H2 is elementary: r k N is at most N,
and on the finitely many N below the threshold the factor exp(c log(N)^ε) is bounded.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3

open Erdos142 Filter Real

/-- The bound holds for all large N. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r 4 N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

/-- Absorption: an eventual bound of this shape for r k extends to all N at least 2,
with a larger constant. -/
def H2 : Prop :=
  ∀ (k : ℕ) (C c ε : ℝ), 0 < C → 0 < c → 0 < ε →
    (∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 2 ≤ N →
      (r k N : ℝ) ≤ C' * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.H1 := by
  rintro ⟨C, c, ε, hC, hc, hε, h⟩ habs
  obtain ⟨C', hC', h'⟩ := habs 4 C c ε hC hc hε h
  exact ⟨C', c, ε, hC', hc, hε, h'⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3
