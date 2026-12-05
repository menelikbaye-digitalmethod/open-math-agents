import Mathlib

/-!
# Maximizing weighted row sup norms by orthogonal mixing

Source: https://mathoverflow.net/questions/103990 (MathOverflow, CC BY-SA).
Credit: @TerryFYL

The columns of the real input matrix are `a j`. An orthogonal row change is
specified by the images of the coordinate vectors under an orthogonal map
`U`. Its transformed entries are the inner products of those vectors with
`a j`. For nonnegative weights, including equal weights as requested, this
states an exact finite optimization formula and attainment. For each choice
of a signed column per row, form a square matrix with these weighted vectors
as its columns. The largest sum of singular values among these matrices is
the desired optimum. Orthonormality of the input rows is optional in the
question and the formula holds for all input matrices.
-/

noncomputable section
namespace OMA.S_mo_103990
open scoped BigOperators
abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Choice (k n : ℕ) := Fin k → Fin (n+1) × Bool

def vector {k n : ℕ} (a : Fin (n+1) → Space k) (w : Fin k → ℝ)
    (c : Choice k n) (i : Fin k) : Space k :=
  (if (c i).2 then w i else -w i) • a (c i).1

def selectedMap {k n : ℕ} (a : Fin (n+1) → Space k) (w : Fin k → ℝ)
    (c : Choice k n) : Space k →ₗ[ℝ] Space k :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ (vector a w c)

def score {k n : ℕ} (a : Fin (n+1) → Space k) (w : Fin k → ℝ)
    (U : Space k ≃ₗᵢ[ℝ] Space k) : ℝ :=
  ∑ i, w i * Finset.univ.sup' Finset.univ_nonempty
    (fun j => |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a j)|)

theorem main : ∀ (k n : ℕ) (a : Fin (n+1) → Space k) (w : Fin k → ℝ),
    (∀ i, 0 ≤ w i) →
    IsGreatest (Set.range (score a w))
      (Finset.univ.sup' Finset.univ_nonempty
        (fun c : Choice k n => ∑ i : Fin k, (selectedMap a w c).singularValues i.val)) := by
  sorry

end OMA.S_mo_103990
