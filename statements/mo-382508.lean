import Mathlib
/-! # Generating a random graph with bounds on degree and diameter
https://mathoverflow.net/questions/382508

Graphs on a prescribed positive number of labelled vertices are represented by
symmetric loopless Boolean adjacency matrices. Strict diameter bound means that
every pair admits a walk of length strictly less than the bound. The finite
sampling pool must be exact, even for infeasible inputs.
-/
namespace OMA.S_mo_382508
abbrev MatrixGraph (n : ℕ) := {a : Fin n → Fin n → Bool // (∀ i, a i i = false) ∧ ∀ i j, a i j = a j i}

def graph {n : ℕ} (a : MatrixGraph n) : SimpleGraph (Fin n) where
  Adj i j := a.val i j = true
  symm := ⟨fun i j h => (a.property.2 i j).symm.trans h⟩
  loopless := ⟨fun i h => by simp [a.property.1 i] at h⟩

instance {n : ℕ} (a : MatrixGraph n) : DecidableRel (graph a).Adj := fun i j => inferInstanceAs (Decidable (a.val i j = true))

def Valid {n : ℕ} (l u d : ℕ) (a : MatrixGraph n) : Prop :=
  (∀ i, l ≤ (graph a).degree i ∧ (graph a).degree i ≤ u) ∧
  ∀ i j, ∃ p : (graph a).Walk i j, p.length < d

theorem main : ∃ pool : (n l u d : ℕ) → Finset (MatrixGraph n),
    ∀ n > 0, ∀ l u d,
      (∀ a, a ∈ pool n l u d ↔ Valid l u d a) ∧
      ((∃ a : MatrixGraph n, Valid l u d a) → ∃ μ : PMF (MatrixGraph n),
        ∀ a, μ a = if a ∈ pool n l u d then ((pool n l u d).card : ENNReal)⁻¹ else 0) := by sorry
end OMA.S_mo_382508
