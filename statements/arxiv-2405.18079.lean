import Mathlib

namespace OMA.S_arxiv_2405_18079

noncomputable def modeEnergy (a b : ℝ) (i j : ℕ) : ℝ :=
  (Real.pi * (i : ℝ) / a) ^ 2 + (Real.pi * (j : ℝ) / b) ^ 2

noncomputable def countModes (a b : ℝ) (minMode : ℕ) (R : ℝ → ℝ → Prop)
    (energy : ℝ) : ℕ :=
  {z : ℕ × ℕ | minMode ≤ z.1 ∧ minMode ≤ z.2 ∧ R (modeEnergy a b z.1 z.2) energy}.ncard

/-- The conjectured extra index shift for every rectangle after Corollary 3.2. -/
theorem main :
    ∀ (a b : ℝ), 0 < a → 0 < b → ∀ k : ℕ, 0 < k →
      ∃ t : ℝ,
        countModes a b 1 (· < ·) t < k ∧
        k ≤ countModes a b 1 (· ≤ ·) t ∧
        k + Nat.floor (4 * Real.sqrt ((k : ℝ) / Real.pi)) + 1 ≤
          countModes a b 0 (· ≤ ·) t := by
  sorry

end OMA.S_arxiv_2405_18079
