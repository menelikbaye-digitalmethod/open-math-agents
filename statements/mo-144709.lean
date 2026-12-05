import Mathlib

/-!
# Maximizing a weighted sum with independent-set constraints

Source: https://mathoverflow.net/questions/144709

Each vertex has nonnegative weight, the total is at most one, and the
total weight of every independent set is at most one half. The question
asks whether a single vertex with weight one half, or the endpoints of an
edge each with weight one half, always attains the maximum.
-/

open scoped BigOperators

namespace OMA.S_mo_144709

def admissible {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
  ∀ s : Finset (Fin n), (∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j) → (∑ i ∈ s, w i) ≤ 1 / 2

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (f : Fin n → ℝ), (∀ i, 0 < f i) →
      (∃ i, ∀ w, admissible G w → (∑ j, f j * w j) ≤ f i / 2) ∨
      (∃ i j, G.Adj i j ∧ ∀ w, admissible G w → (∑ k, f k * w k) ≤ (f i + f j) / 2) := by
  sorry

end OMA.S_mo_144709
