import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2
Credit: @SSmurf

The dyadic bound follows from the same bound for all N at least 2 (H1), by the elementary
specialization N = b^m (H2): log(b^m)^ε = (log b)^ε m^ε, so the constant c becomes c (log 2)^ε.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Erdos142 Real

/-- For every k at least 6, r k N is at most C N exp(-c log(N)^(1/D)) for all N at least 2. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ (1 / (D : ℝ)))

/-- Specialization of such a bound to the powers b^m. -/
def H2 : Prop :=
  ∀ (k b : ℕ) (C c ε : ℝ), 2 ≤ b → 0 ≤ ε →
    (∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) →
    ∀ m : ℕ, 1 ≤ m →
      (r k (b ^ m) : ℝ) ≤ C * ((b ^ m : ℕ) : ℝ) * exp (-(c * log (b : ℝ) ^ ε) * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, D, hC, hc, hD, h⟩ := h1 k hk
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hl : 0 < log (2 : ℝ) ^ (1 / (D : ℝ)) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨C, c * log (2 : ℝ) ^ (1 / (D : ℝ)), D, hC, mul_pos hc hl, hD, fun m hm => ?_⟩
  have := h2 k 2 C c (1 / (D : ℝ)) le_rfl (by positivity) h m hm
  simpa using this

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
