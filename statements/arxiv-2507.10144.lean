import Mathlib

/-!
# Matrix polynomial interpolation at block Vandermonde nodes

Source: https://arxiv.org/abs/2507.10144

Nian Shao, *A Structural Bound for Cluster Robustness of Randomized Small-Block
Lanczos*, Proposition 1 (v2). Coefficients act on the right of the powers of
the argument. The conclusion includes the unique fundamental polynomials
and their interpolation formula at scalar matrices.
-/

namespace OMA.S_arxiv_2507_10144

open Matrix

abbrev Mat (b : ℕ) := Matrix (Fin b) (Fin b) ℝ

def eval {b d : ℕ} (C : Fin d → Mat b) (B : Mat b) : Mat b :=
  ∑ i, B ^ i.val * C i

def vandermonde {b d : ℕ} (B : Fin d → Mat b) :
    Matrix (Fin d × Fin b) (Fin d × Fin b) ℝ :=
  fun ⟨k, i⟩ ⟨l, j⟩ => (B k ^ l.val) i j

theorem main : ∀ (b d : ℕ) (B : Fin d → Mat b), (vandermonde B).det ≠ 0 →
    ∃! F : Fin d → Fin d → Mat b,
      (∀ k j, eval (F k) (B j) = if j = k then 1 else 0) ∧
      ∀ (C : Fin d → Mat b) (t : ℝ),
        eval C (t • (1 : Mat b)) =
          ∑ k, eval (F k) (t • (1 : Mat b)) * eval C (B k) := by sorry

end OMA.S_arxiv_2507_10144
