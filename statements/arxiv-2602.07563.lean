import Mathlib

/-!
# Zero-free disk for the minimum bipartite matching cost

Source: https://arxiv.org/html/2602.07563, Conjecture 11.
A k-matching is represented by an enumeration of its distinct row and
column endpoints. The cost is the minimum over these finite choices.
Independent mean-one exponential edge costs give the product density
exp(-sum of the entries) on the nonnegative orthant.
-/

namespace OMA.S_arxiv_2602_07563

open MeasureTheory

abbrev Costs (m n : ℕ) := Fin m → Fin n → ℝ

noncomputable def minCost {m n : ℕ} (k : ℕ) (a : Costs m n) : ℝ :=
  sInf {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
    v = ∑ i, a (row i) (col i)}

noncomputable def momentGF (k m n : ℕ) (z : ℂ) : ℂ :=
  ∫ a : Costs m n in {a | ∀ i j, 0 ≤ a i j},
    Complex.exp (z * (minCost k a : ℂ) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))

theorem main :
    ∀ (k m n : ℕ), 0 < k → k ≤ m → k ≤ n →
      ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k → momentGF k m n z ≠ 0 := by
  sorry

end OMA.S_arxiv_2602_07563
