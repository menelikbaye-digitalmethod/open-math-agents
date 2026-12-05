import Mathlib

open scoped BigOperators

namespace OMA.S_mo_266731

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

noncomputable def score {n m : ℕ} (Φ Ψ : Fin n → Square m) (f : Fin n → Fin n) : ℂ :=
  ∑ i, (Φ i * Ψ (f i)).trace

noncomputable def nonPermutations (n : ℕ) : Finset (Fin n → Fin n) := by
  classical
  exact Finset.univ.filter fun f => ¬ Function.Bijective f

noncomputable def defect {n m : ℕ} (Φ Ψ : Fin n → Square m) : ℝ :=
  ∑ F ∈ (nonPermutations n).powerset, ‖∑ f ∈ F, score Φ Ψ f‖

def Feasible (n m : ℕ) : Prop :=
  n < m ∧ ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ ∃ Φ Ψ : Fin n → Square m,
    ∀ σ : Equiv.Perm (Fin n),
      (score Φ Ψ σ).im = 0 ∧ defect Φ Ψ < ε * (score Φ Ψ σ).re

-- Source https://mathoverflow.net/questions/266731.
-- The ordered inequality requires the permutation trace on its right to be real.
-- The score is written as the sum of traces by linearity.
theorem main : ∀ n m : ℕ, Feasible n m ↔ n = 1 ∧ 1 < m := by sorry

end OMA.S_mo_266731
