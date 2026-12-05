import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3

open Filter

def H1 : Prop :=
  ∀ C δ : ℝ, 0 < C → 0 < δ → ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ / 2)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2.H2 := by
  intro habsorb hcore k hk
  obtain ⟨C, δ, hC, hδ, hb⟩ := hcore k hk
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hb, habsorb C δ hC hδ] with p hp hle hprime E hfree
  exact (hp hprime E hfree).trans hle

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
