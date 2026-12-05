import Mathlib

namespace OMA.S_arxiv_2503_01665

open scoped BigOperators

private abbrev Placement (n d : ℕ) := Fin n → Fin d → ℝ

private def squaredDistance {n d : ℕ} (p : Placement n d) (u v : Fin n) : ℝ :=
  ∑ j : Fin d, (p u j - p v j) ^ 2

private noncomputable def squaredEdgeLength {n d : ℕ} (p : Placement n d)
    (edge : Finset (Fin n)) : ℝ :=
  ∑ u ∈ edge, ∑ v ∈ edge, if u < v then squaredDistance p u v else 0

/-- The Cayley–Menger determinant of a face. It is a fixed nonzero
multiple of its squared volume in each face dimension, so its
differential can be used to compute the same rigidity rank. -/
private noncomputable def cayleyMenger {n d : ℕ} (p : Placement n d)
    (face : Finset (Fin n)) : ℝ :=
  Matrix.det (fun
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some u, some v => squaredDistance p u.val v.val :
    Matrix (Option ↥face) (Option ↥face) ℝ)

/-- The Jacobian of a polynomial invariant has its maximum rank on
generic placements. Here the rows are the specified edges or faces. -/
private noncomputable def genericRank {n d : ℕ}
    (rows : Finset (Finset (Fin n)))
    (invariant : Placement n d → Finset (Fin n) → ℝ) : ℕ :=
  sSup (Set.range fun p : Placement n d =>
    Matrix.rank (fun (row : ↥rows) (col : Fin n × Fin d) =>
      fderiv ℝ (fun q : Placement n d => invariant q row.val) p
        (Pi.single col.1 (Pi.single col.2 1))))

/-- The largest size of a set of independent edges that can be assigned
injectively to incident faces. Taking just the edges used in a matching
is equivalent to maximizing the matching number over independent sets. -/
private noncomputable def independentMatchingRank {n : ℕ} (d : ℕ)
    (edges faces : Finset (Finset (Fin n))) : ℕ :=
  sSup {m | ∃ chosen : Finset (Finset (Fin n)),
    chosen ⊆ edges ∧ chosen.card = m ∧
    genericRank (d := d) chosen squaredEdgeLength = m ∧
    ∃ assign : ↥chosen → ↥faces,
      Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val}

/-- Lew, Nevo, Peled and Raz, arXiv:2503.01665, Conjecture 9
(https://arxiv.org/html/2503.01665).
The generic k-volume rigidity rank of a k-dimensional simplicial
complex equals the best incidence matching number available using an
independent set of edges in the ordinary d-dimensional rigidity matroid. -/
theorem main :
    ∀ (d k n : ℕ), 3 ≤ d → 1 ≤ k → k ≤ d - 1 → d + 2 ≤ n →
      ∀ X : Finset (Finset (Fin n)),
        (∀ v : Fin n, {v} ∈ X) →
        (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
        (∀ A ∈ X, A.card ≤ k + 1) →
        (∃ A ∈ X, A.card = k + 1) →
        let edges := X.filter fun A => A.card = 2
        let faces := X.filter fun A => A.card = k + 1
        genericRank (d := d) faces cayleyMenger =
          independentMatchingRank d edges faces := by
  sorry

end OMA.S_arxiv_2503_01665
