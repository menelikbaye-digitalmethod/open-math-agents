import Mathlib

/-!
# Taut string algorithm and TV-minimization equivalence

Source: https://mathoverflow.net/questions/382140
Credit: @marcusbuffett
-/

namespace OMA.S_mo_382140

open scoped BigOperators

def tvObjective {n : ℕ} (y x : Fin n → ℝ) (lam : ℝ) : ℝ :=
  (∑ i, (y i - x i)^2) +
    lam * ∑ i : Fin (n - 1), |x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩|

def cumulative {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i : Fin n, if i.val < k.val then x i else 0

def tube {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) (s : Fin (n + 1) → ℝ) : Prop :=
  s 0 = 0 ∧ s (Fin.last n) = cumulative y (Fin.last n) ∧
    ∀ k, |s k - cumulative y k| ≤ lam

noncomputable def length {n : ℕ} (s : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.sqrt (1 + (s i.succ - s i.castSucc)^2)

/-- Do TV minimizers correspond to shortest feasible strings under cumulative sums,
with the same parameter in the objective and the tube? -/
theorem main :
    ∀ (n : ℕ) (y x : Fin n → ℝ) (lam : ℝ), 0 ≤ lam →
      ((∀ z, tvObjective y x lam ≤ tvObjective y z lam) ↔
        tube y lam (cumulative x) ∧
          ∀ s, tube y lam s → length (cumulative x) ≤ length s) := by
  sorry

end OMA.S_mo_382140
