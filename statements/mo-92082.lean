import Mathlib

/-!
# Faces of a polytope

Source: https://mathoverflow.net/questions/92082
Credit: @harryxo

Let a₁, …, aₙ be points of ℝᵐ in general position, with n > m. No hyperplane
contains more than m of the points. Let k < m, and suppose the polyhedron P
defined by aᵢ · x ≤ 0 for i ≤ k and aᵢ · x ≤ 1 for i > k is bounded.
How can all the faces of P be characterized?

The characterization in `main` is that a face is either empty or obtained by
requiring equality in a selected subset of the defining inequalities. Taking
no indices gives P. A disproof would exhibit a face missed by this
characterization or an equality section that fails to be a face.

Formalization notes:
* Coordinates and constraint indices are indexed by `Fin m` and `Fin n`.
  Thus the first k bounds, including none when k is zero, are exactly those
  with zero-based index less than k.
* Nonzero normals and a real offset describe the affine hyperplanes used in
  the general-position assumption.
* A face means a convex extreme subset of P, including the empty face and P.
* Boundedness uses the coordinate product norm. It defines the same bounded
  sets as the Euclidean norm in finite dimension.
-/

namespace OMA.S_mo_92082

def bound {n : ℕ} (k : ℕ) (i : Fin n) : ℝ :=
  if i.val < k then 0 else 1

def polyhedron {m n : ℕ} (k : ℕ) (a : Fin n → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i, dotProduct (a i) x ≤ bound k i}

theorem main :
    ∀ (m n k : ℕ) (a : Fin n → Fin m → ℝ), m < n → k < m →
      (∀ (c : Fin m → ℝ) (r : ℝ), c ≠ 0 →
        {i : Fin n | dotProduct c (a i) = r}.ncard ≤ m) →
      Bornology.IsBounded (polyhedron k a) →
      ∀ F : Set (Fin m → ℝ),
        (Convex ℝ F ∧ IsExtreme ℝ (polyhedron k a) F) ↔
          F = ∅ ∨ ∃ I : Finset (Fin n),
            F = {x ∈ polyhedron k a | ∀ i ∈ I, dotProduct (a i) x = bound k i} := by
  sorry

end OMA.S_mo_92082
