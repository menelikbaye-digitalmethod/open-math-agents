import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Extremal-function reduction of the eventual 4-AP threshold

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2.H1`
(every `S ⊆ [1, M]` with more than `C * M * exp (-c * (log M) ^ ε)` elements contains a 4-term progression,
for all large `M`) into:

1. `H1` (extremal bound): `r 4 N ≤ C * N * exp (-c * (log N) ^ ε)` for all large `N`.
2. `H2` (progression-free sets are bounded by the extremal function): for `k ≥ 2`, a set `S ⊆ [1, N]` with no
   `k`-term progression `a + i d` (`0 < d`) has at most `r k N` elements.
-/

-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2

open Erdos142 Filter Real

/-- Eventual stretched-exponential bound for the extremal function `r 4`. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r 4 N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

/-- A `k`-AP-free subset of `[1, N]` (stated with explicit progressions) is no larger than `r k N`. -/
def H2 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → S.card ≤ r k N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2
  obtain ⟨C, c, ε, hC, hc, hε, hev⟩ := h1
  refine ⟨C, c, ε, hC, hc, hε, hev.mono fun M hM S hS hgt => ?_⟩
  by_contra hno
  have hle : (S.card : ℝ) ≤ (r 4 M : ℝ) := by exact_mod_cast h2 4 M (by norm_num) S hS hno
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2
