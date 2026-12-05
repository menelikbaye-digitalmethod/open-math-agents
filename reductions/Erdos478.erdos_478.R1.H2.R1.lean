import OMAReductions.R_Erdos478_erdos_478_R1

namespace OMA.R_Erdos478_erdos_478_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    1 / Real.exp 1 - ε / 2 <
      (((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    (((Finset.univ : Finset (ZMod p)).filter
      (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ) <
      1 / Real.exp 1 + ε / 2

theorem main : H1 → H2 → OMA.R_Erdos478_erdos_478_R1.H2 := by
  intro lower upper ε hε
  obtain ⟨P₁, hP₁⟩ := lower ε hε
  obtain ⟨P₂, hP₂⟩ := upper ε hε
  refine ⟨max P₁ P₂, ?_⟩
  intro p _ hp
  have hlower := hP₁ p (le_trans (Nat.le_max_left _ _) hp)
  have hupper := hP₂ p (le_trans (Nat.le_max_right _ _) hp)
  rw [abs_lt]
  constructor <;> linarith

end OMA.R_Erdos478_erdos_478_R1_H2_R1
