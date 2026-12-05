import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1

-- Reduction Erdos617.erdos_617.R1.H3.R1.H2.R1 of step Erdos617.erdos_617.R1.H3.R1.H2
-- Credit: @Cameron-Lyons

/-!
Reduction Erdos617.erdos_617.R1.H3.R1.H2.R1 of step Erdos617.erdos_617.R1.H3.R1.H2
(Erdős–Gyárfás balanced colourings, all r ≥ 7, colour 0 no more frequent than average).

Split the verified range 7 ≤ r ≤ 10 from r ≥ 11, keeping the step's statement unchanged.

* H1: the step's colouring statement for 7 ≤ r ≤ 10. This is a real theorem: a complete Lean proof of
  the full Erdős–Gyárfás statement for 3 ≤ r ≤ 10 (no sparsity hypothesis needed) is in
  github.com/Cameron-Lyons/formal-math-lab, erdos/617-missing-colors (Erdos617.missing_of_at_most_ten_colors),
  and is being sent as the proof of this step.
* H2: the step's colouring statement for r ≥ 11, unchanged. The same development shows that
  a minimal counterexample needs r ≥ 11, so this is where the remaining difficulty lies.

Written with Antigravity (AI-assisted).
-/

namespace OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (r : ℕ) (_ : r ≥ 7) (_ : r ≤ 10) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card ≤ r * (r ^ 2 + 1) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H2 : Prop :=
  ∀ (r : ℕ) (_ : r ≥ 11) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card ≤ r * (r ^ 2 + 1) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R1_H3_R1.H2 := by
  intro h1 h2 r hr coloring hc
  by_cases h10 : r ≤ 10
  · exact h1 r hr h10 coloring hc
  · exact h2 r (by omega) coloring hc

end OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1
