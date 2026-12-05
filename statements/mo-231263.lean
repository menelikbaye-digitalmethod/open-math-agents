import Mathlib

/-! # A representation similar to coadjoint representation?
Source: https://mathoverflow.net/questions/231263

The representation on the span of `M_{i,d+1}` is the standard vector
representation of `SO(d)` (and infinitesimally of `so(d)`), not a new
coadjoint representation. We realize `so(d+1)` using the index set
`Fin d ⊕ Unit`. The off-diagonal block `off v` is exactly the linear
combination of the generators `M_{i,d+1}` with coefficients `v i`.
The theorem identifies this entire subspace, gives its linear coordinates,
and intertwines both conjugation and the infinitesimal commutator with
the usual vector action. -/
namespace OMA.S_mo_231263

def off {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol Unit v) (-Matrix.replicateRow Unit v) 0

def block {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks A 0 0 (t • 1 : Matrix Unit Unit ℝ)

theorem main : ∀ d : ℕ,
    Function.Injective (@off d) ∧
    (∀ (v w : Fin d → ℝ) (c : ℝ), off (v + c • w) = off v + c • off w) ∧
    (∀ X : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ,
      (∃ v, off v = X) ↔
      X.transpose = -X ∧ (∀ i j, X (.inl i) (.inl j) = 0) ∧
        X (.inr ()) (.inr ()) = 0) ∧
    (∀ (A : Matrix (Fin d) (Fin d) ℝ), A.transpose = -A →
      ∀ v, block A 0 * off v - off v * block A 0 = off (A.mulVec v)) ∧
    (∀ (Q : Matrix (Fin d) (Fin d) ℝ),
      Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ →
      ∀ v, block Q 1 * off v * (block Q 1).transpose = off (Q.mulVec v)) := by
  sorry
end OMA.S_mo_231263
