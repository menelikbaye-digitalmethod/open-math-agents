import Mathlib

/-!
# Existence and uniqueness of both finite-sample concave regression estimators

Charles R. Doss, *Concave regression: value-constrained estimation and
likelihood ratio-based inference*, Proposition 1 and equations (10)–(12).
https://arxiv.org/abs/1805.09873

The feasible vectors are given by the linear secant inequalities for concavity
on the sorted design points. The constrained fit adds the requirement that the
coordinate at the null design point is zero. If that point is inserted,
its response is zero, so including it in the squared loss contributes zero.
-/

namespace OMA.S_arxiv_1805_09873

abbrev Sample (n : ℕ) := EuclideanSpace ℝ (Fin n)

def concaveValues {n : ℕ} (x : Fin n → ℝ) : Set (Sample n) :=
  {r | ∀ i j k, i < j → j < k →
    (r j - r i) * (x k - x j) ≥ (r k - r j) * (x j - x i)}

def bestFit {n : ℕ} (y : Sample n) (K : Set (Sample n)) (r : Sample n) : Prop :=
  r ∈ K ∧ ∀ s ∈ K, ‖y - r‖ ^ 2 / 2 ≤ ‖y - s‖ ^ 2 / 2

theorem main :
    (∀ (n : ℕ) (x : Fin (n + 1) → ℝ), StrictMono x →
      ∀ y : Sample (n + 1), ∃! r, bestFit y (concaveValues x) r) ∧
    (∀ (n₀ : ℕ) (x : Fin (n₀ + 1) → ℝ), StrictMono x →
      ∀ (y : Sample (n₀ + 1)) (k₀ : Fin (n₀ + 1)),
        ∃! r, bestFit y (concaveValues x ∩ {r | r k₀ = 0}) r) := by
  sorry

end OMA.S_arxiv_1805_09873
