import Mathlib

namespace OMA.S_arxiv_2112_01385

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

def cyclicShift {length : ℕ} (i : Fin length) (bySteps : ℕ) : Fin length :=
  ⟨(i.val + bySteps) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def ContainsTightCycle {n : ℕ} (E : Edges n) (length : ℕ) : Prop :=
  ∃ vertices : Fin length ↪ Fin n, ∀ i : Fin length,
    {vertices i, vertices (cyclicShift i 1), vertices (cyclicShift i 2)} ∈ E

noncomputable def inducedEdgeCount {n : ℕ} (E : Edges n) (U : Finset (Fin n)) : ℕ :=
  (E.filter fun e => e ⊆ U).card

def AttainableDensity (length : ℕ) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ (n : ℕ) (E : Edges n), N ≤ n ∧
        (∀ e ∈ E, e.card = 3) ∧ ¬ ContainsTightCycle E length ∧
        ∀ U : Finset (Fin n), ε * (n : ℝ) ≤ (U.card : ℝ) →
          p * (U.card.choose 3 : ℝ) ≤ (inducedEdgeCount E U : ℝ)

/-- Theorem 1.1 on the uniform Turán density of tight three-uniform cycles. -/
theorem main :
    ∀ length : ℕ, 5 ≤ length →
      IsLUB {p : ℝ | AttainableDensity length p} (if 3 ∣ length then 0 else (4 / 27 : ℝ)) := by
  sorry

end OMA.S_arxiv_2112_01385
