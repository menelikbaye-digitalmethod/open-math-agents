import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic

namespace OMA.S_arxiv_2311_03249

abbrev EdgeColoring (n s : ℕ) := Fin n → Fin n → Fin s

def IsSymmetric {n s : ℕ} (c : EdgeColoring n s) : Prop :=
  ∀ u v, c u v = c v u

def UsesEveryColor {n s : ℕ} (c : EdgeColoring n s) : Prop :=
  ∀ a : Fin s, ∃ u v : Fin n, u ≠ v ∧ c u v = a

def ContainsPattern {n k s t : ℕ} (c : EdgeColoring n s) (pattern : EdgeColoring k t) : Prop :=
  ∃ e : Fin k ↪ Fin n,
    ∀ u v, u ≠ v → (c (e u) (e v)).val = (pattern u v).val

def MissesAColor {n s : ℕ} (c : EdgeColoring n s) (S : Finset (Fin n)) : Prop :=
  ∃ a : Fin s, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v ≠ a

/-- The multicolour Erdős–Hajnal conjecture with a fixed labelled pattern. -/
theorem main :
    ∀ (k t s : ℕ), 2 ≤ k → 2 ≤ t → t ≤ s →
      ∀ pattern : EdgeColoring k t, IsSymmetric pattern → UsesEveryColor pattern →
        ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
          ∀ n : ℕ, k ≤ n →
            ∀ c : EdgeColoring n s, IsSymmetric c → ¬ ContainsPattern c pattern →
              ∃ S : Finset (Fin n), MissesAColor c S ∧
                C * Real.rpow (n : ℝ) ε ≤ (S.card : ℝ) := by
  sorry

end OMA.S_arxiv_2311_03249
