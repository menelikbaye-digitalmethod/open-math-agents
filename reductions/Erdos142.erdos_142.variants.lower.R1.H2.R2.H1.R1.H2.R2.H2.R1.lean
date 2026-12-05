import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2

-- Reduction of the longer-AP prime-cyclic branch into k = 6 and k >= 7.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1

open Filter Real

/-- The logarithmic prime-cyclic bound for six-term progressions. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

/-- The same logarithmic prime-cyclic bound for every length at least seven. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main :
    H1 → H2 →
      OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2.H2 := by
  intro h6 hlong k hk
  rcases eq_or_lt_of_le hk with rfl | hk7
  · exact h6
  · exact hlong k hk7

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1
