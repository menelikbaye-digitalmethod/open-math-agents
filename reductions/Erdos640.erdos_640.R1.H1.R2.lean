import OMAReductions.R_Erdos640_erdos_640_R1

-- Reduction Erdos640.erdos_640.R1.H1.R2 of step Erdos640.erdos_640.R1.H1
-- Credit: @Wrosoly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 640, path step: split by fixed chromatic threshold

This is an independent complement to the connectivity reduction in slot `R1`: the first three
chromatic thresholds are isolated as concrete cases, leaving only the higher tail uniform.
-/

namespace OMA.R_Erdos640_erdos_640_R1_H1_R2

open SimpleGraph

/-- Threshold `k = 3`. -/
def H1 : Prop :=
  ∀ k : ℕ, k = 3 → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- Threshold `k = 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, k = 4 → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- Threshold `k = 5`. -/
def H3 : Prop :=
  ∀ k : ℕ, k = 5 → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

/-- The remaining thresholds `k ≥ 6`. -/
def H4 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ N : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
      (k : ℕ∞) ≤ (G.induce {x | x ∈ p.support}).chromaticNumber

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos640_erdos_640_R1.H1 := by
  intro h3 h4 h5 htail k hk
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with h | h | h | h
  · exact h3 k h
  · exact h4 k h
  · exact h5 k h
  · exact htail k h

end OMA.R_Erdos640_erdos_640_R1_H1_R2
