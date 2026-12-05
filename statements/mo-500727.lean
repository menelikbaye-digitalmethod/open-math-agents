import Mathlib

/-! # Weighted blow-ups: graph closure vs. toric definition
https://mathoverflow.net/questions/500727

Affine character semigroups on the chart with projective coordinate `i` nonzero.
For the graph, restrict functions from the product to the dense graph torus:
ordinary affine monomials contribute `a`, and weighted-projective chart monomials
contribute the weight-zero Laurent exponents `b` (only `i` is inverted).
For the star subdivision take the dual of the cone on `w` and the `e_j`, `j ≠ i`.
-/
namespace OMA.S_mo_500727

def wt {n : ℕ} (w : Fin n → ℕ) (m : Fin n → ℤ) : ℤ := ∑ j, (w j : ℤ) * m j

def graphChart {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : Set (Fin n → ℤ) :=
  {m | ∃ a b : Fin n → ℤ, m = a + b ∧ (∀ j, 0 ≤ a j) ∧ (∀ j, j ≠ i → 0 ≤ b j) ∧ wt w b = 0}

def toricChart {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : Set (Fin n → ℤ) :=
  {m | (∀ j, j ≠ i → 0 ≤ m j) ∧ 0 ≤ wt w m}

theorem main : (∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℕ), (∀ j, 0 < w j) →
    ∀ (i : Fin n) (m : Fin n → ℤ), m ∈ toricChart w i ↔
      ∃ k : ℕ, 0 < k ∧ k • m ∈ graphChart w i) ∧
    (let w : Fin 2 → ℕ := ![2,3]; graphChart w 0 ≠ toricChart w 0) := by sorry

end OMA.S_mo_500727
