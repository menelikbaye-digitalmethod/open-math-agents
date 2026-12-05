import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Counterexamples to the stacked maximal-rank conjecture

For two column blocks, reordering the rows places both boundary rows of
each degree first and the interior rows afterward. This changes no rank.
The theorem states the resulting rank defect in two parameter cases from
the question. The upper bounds hold after specialization over any field.

Source: https://mathoverflow.net/questions/386231
-/

universe u

namespace OMA.S_mo_386231

abbrev Boundary (δ : ℕ) := Fin (δ + 1) × Bool

abbrev Interior (δ : ℕ) := Σ d : Fin (δ + 1), Fin d.val

def boundary {K : Type u} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    Matrix (Boundary δ) (Bool × Fin s) K :=
  fun r c => if r.2 = c.1 then
    (if c.1 then b c.2 ^ r.1.val else a c.2 ^ r.1.val) else 0

def interior {K : Type u} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    Matrix (Interior δ) (Bool × Fin s) K :=
  fun r c => if c.1 then
      a c.2 ^ (r.1.val - r.2.val) * b c.2 ^ r.2.val
    else a c.2 ^ (r.1.val - (r.2.val + 1)) * b c.2 ^ (r.2.val + 1)

def stacked {K : Type u} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    Matrix (Boundary δ ⊕ Interior δ) (Bool × Fin s) K :=
  Matrix.fromRows (boundary δ s a b) (interior δ s a b)

theorem main : ∀ (K : Type u) [Field K],
    (∀ (a b : Fin 13 → K), (stacked 5 13 a b).rank < 26) ∧
    (∀ (a b : Fin 14 → K), (stacked 5 14 a b).rank < 27) := by
  sorry

end OMA.S_mo_386231
