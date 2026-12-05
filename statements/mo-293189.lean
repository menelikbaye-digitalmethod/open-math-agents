import Mathlib

/-! # Fast Comparing of the Volume of Simplices Defined by Sidelengths
Source: https://mathoverflow.net/questions/293189 -/

namespace OMA.S_mo_293189

open Matrix

def cm {n : ℕ} (s : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  fromBlocks !![0, 1; 1, 0] (fun i j => if i = 0 then 1 else s none (some j))
    (fun i j => if j = 0 then 1 else s (some i) none) (fun i j => s (some i) (some j))

def reduced {n : ℕ} (s : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => s (some i) none + s none (some j) - s (some i) (some j)

/-- Dense elimination budget: when `k` rows remain below the pivot there
are `k` divisions, `k*k` multiply-subtract updates, and one multiplication
into the accumulator. Pivot tests and row permutations are not counted. -/
def denseCost : ℕ → ℕ
  | 0 => 0
  | k+1 => denseCost k + k + 2*k*k + 1

noncomputable def edgeGram {n : ℕ} (p : Option (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => inner ℝ (p (some i) - p none) (p (some j) - p none)

noncomputable def vol {n : ℕ} (p : Option (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (edgeGram p).det / n.factorial

noncomputable def squaredSides {n : ℕ} (p : Option (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ := fun i j => dist (p i) (p j) ^ 2

/-- Starting from squared sidelengths (the common preprocessing for both
methods), the smaller Gram determinant takes fewer field operations than
running ordinary dense Gaussian elimination on the full Cayley–Menger matrix.
This is a strict operation-count improvement for that baseline, not a claim
about the optimal complexity of evaluating Cayley–Menger determinants. -/
theorem main : ∀ n : ℕ,
    2*n*n + denseCost n < denseCost (n+2) ∧
    (∀ s : Matrix (Option (Fin n)) (Option (Fin n)) ℝ,
      (cm s).det = (-1 : ℝ)^(n+1) * (reduced s).det) ∧
    (∀ p q : Option (Fin n) → EuclideanSpace ℝ (Fin n),
      vol p < vol q ↔ (reduced (squaredSides p)).det < (reduced (squaredSides q)).det) := by
  sorry

end OMA.S_mo_293189
