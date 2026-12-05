import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1
import Mathlib

/-!
H1 proves domination by a positive comparison sequence on every finite
interval of indices at least two. H2 retains the open density for each progression length at least five
estimate only for sufficiently large N. Main increases the leading constant
to cover the exceptional finite interval, obtaining the parent estimate for
all N at least two while preserving the decay parameters.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ f g : ℕ → ℝ, (∀ m, 2 ≤ m → 0 < g m) → ∀ N : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → m < N → f m ≤ C * g m

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro finite_bound density k hk
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := density k hk
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  let g : ℕ → ℝ := fun N => (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)
  have hg : ∀ N, 2 ≤ N → 0 < g N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    dsimp [g]
    positivity
  obtain ⟨D, hD, hprefix⟩ := finite_bound (fun N => (r k N : ℝ)) g hg M
  refine ⟨max C D, c, ε, lt_of_lt_of_le hC (le_max_left _ _), hc, hε, ?_⟩
  intro N hN
  have hbound : (r k N : ℝ) ≤ max C D * g N := by
    by_cases hlarge : M ≤ N
    · have htail : (r k N : ℝ) ≤ C * g N := by
        simpa only [g, mul_assoc] using hM N hlarge
      exact htail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg N hN).le)
    · exact (hprefix N hN (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg N hN).le)
  simpa only [g, mul_assoc] using hbound

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2
