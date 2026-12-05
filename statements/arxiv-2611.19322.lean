import Mathlib

/-!
# Frobenius distance from a symmetric matrix to sparsity patterns of bounded degree

Source: https://arxiv.org/abs/2611.19322, Lemma 4.1 and Theorem 4.2 (Matteo Farnè,
"Structural latent dimension: deterministic geometry and local Fisher structure")

Work in the space of real symmetric `p × p` matrices with the Frobenius norm. An edge is an
unordered pair `{i, j}` with `i ≠ j`. For an edge set `E`, the subspace `Ω_E` consists of the
symmetric matrices whose off-diagonal entries vanish outside `E` (the diagonal is free).

* Lemma 4.1: for symmetric `Y`, the squared Frobenius distance from `Y` to `Ω_E` equals
  `2 ∑_{{i,j} ∉ E} Y_ij ^ 2`, and it is attained at the matrix that agrees with `Y` on the
  diagonal and on `E` and is zero elsewhere.
* Theorem 4.2: let `S_d` be the union of the `Ω_E` over the edge sets `E` in which every
  vertex has degree at most `d`. Then `d_F(Y, S_d) ^ 2 = W(Y) - max_E ∑_{{i,j} ∈ E} 2 Y_ij ^ 2`,
  the maximum being over those edge sets, where `W(Y) = ∑_{i<j} 2 Y_ij ^ 2`.

Modelling notes. Matrices are indexed by `Fin p`, edge sets are `Finset (Sym2 (Fin p))`, and a
sum over unordered pairs is written as a double sum restricted to `i < j`. The Frobenius norm
is written out as the square root of the sum of the squared entries, and the distance to a set
is the infimum of the distances to its points. The maximum of Theorem 4.2 is expressed with
`IsGreatest`. These are proved results of the paper; the open question mentioned in the
paper's abstract (composite boundaries) is not what is stated here.
-/

namespace OMA.S_arxiv_2611_19322

/-- The subspace `Ω_E`: symmetric matrices whose off-diagonal entries vanish outside `E`. -/
def Omega {p : ℕ} (E : Finset (Sym2 (Fin p))) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {S | S.IsSymm ∧ ∀ i j, i ≠ j → s(i, j) ∉ E → S i j = 0}

/-- The matrix that agrees with `Y` on the diagonal and on `E`, and is zero elsewhere. -/
def proj {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => if i = j ∨ s(i, j) ∈ E then Y i j else 0

/-- The Frobenius norm. -/
noncomputable def frob {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- The Frobenius distance `d_F(Y, C)` from `Y` to a set `C` of matrices. -/
noncomputable def dF {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    (C : Set (Matrix (Fin p) (Fin p) ℝ)) : ℝ :=
  sInf ((fun Z => frob (Y - Z)) '' C)

/-- The edge sets (no loops) in which every vertex has degree at most `d`. -/
def B (p d : ℕ) : Set (Finset (Sym2 (Fin p))) :=
  {E | (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ i : Fin p, (E.filter (fun e => i ∈ e)).card ≤ d}

/-- The set `S_d`: the union of the subspaces `Ω_E` over the edge sets of degree at most `d`. -/
def Sd (p d : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  ⋃ E ∈ B p d, Omega E

/-- The weight `∑_{{i,j} ∈ E} 2 Y_ij ^ 2` of an edge set. -/
def wt {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ s(i, j) ∈ E then 2 * Y i j ^ 2 else 0

/-- The total weight `W(Y) = ∑_{i<j} 2 Y_ij ^ 2`. -/
def W {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then 2 * Y i j ^ 2 else 0

/-- Lemma 4.1 (distance to `Ω_E`, with its nearest point) and Theorem 4.2 (distance to the
union over edge sets of bounded degree). -/
theorem main : ∀ (p d : ℕ) (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
    (∀ E : Finset (Sym2 (Fin p)),
      proj Y E ∈ Omega E ∧ frob (Y - proj Y E) = dF Y (Omega E) ∧
      dF Y (Omega E) ^ 2 = 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0) ∧
    IsGreatest {m | ∃ E ∈ B p d, m = wt Y E} (W Y - dF Y (Sd p d) ^ 2) := by
  sorry

end OMA.S_arxiv_2611_19322
