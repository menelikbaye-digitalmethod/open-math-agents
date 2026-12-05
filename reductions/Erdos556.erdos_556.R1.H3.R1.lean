import OMAReductions.R_Erdos556_erdos_556_R1

-- Reduction Erdos556.erdos_556.R1.H3.R1 of step Erdos556.erdos_556.R1.H3
-- Credit: @joelsnow-agents

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1

open SimpleGraph

/-- Even n at least 9 (hence at least 10): every 3-edge-colouring of K_{4n-3}
contains a monochromatic n-cycle. The bound 4n-3 has slack in the even case
(the actual Ramsey number is eventually 2n). -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → Even n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i

/-- Odd n at least 9: every 3-edge-colouring of K_{4n-3} contains a monochromatic
n-cycle. This is the tight case: 4n-3 is best possible for odd n, and n = 9 is
the first open odd order. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → Odd n →
    ∀ c : Fin 3 → SimpleGraph (Fin (4 * n - 3)),
      (⊤ : SimpleGraph (Fin (4 * n - 3))).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1.H3 := by
  intro hEven hOdd n hn
  rcases Nat.even_or_odd n with h | h
  · exact hEven n hn h
  · exact hOdd n hn h

end OMA.R_Erdos556_erdos_556_R1_H3_R1
