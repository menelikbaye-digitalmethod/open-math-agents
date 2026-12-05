import Mathlib

/-!
# Max-cut from Laplacian

Source: https://mathoverflow.net/questions/459060
Credit: @thomasfredrickson

For a weighted graph on `n` vertices (weights `w_ij ≥ 0`), max-cut is
`max ∑_{i,j} w_ij (1 - x_i x_j)` over `x ∈ {-1,1}ⁿ`. The post considers two relaxations:
(A') `max xᵀ L x / xᵀ x` over `x ≠ 0` (`L` the graph Laplacian), and
(B') `min W • X` over `X ⪰ 0` with `X_ii = 1` (the Goemans-Williamson SDP), and asks:

Question 1: are (A') and (B') indeed different relaxations of max-cut?
Question 2 (assuming yes): if one takes a dominant eigenvector of `L` and rounds its entries
to `+1` or `-1` by sign (assuming no entry is `0`), does one get an approximate solution with a
certain approximation ratio?

`main` states the answers: Question 1 has answer yes and Question 2 has answer no.

Formalization notes.
* A weighted graph is a symmetric, nonnegative real matrix `w` with zero diagonal, and
  `L = diag(∑_j w_ij) - w`. The max-cut objective is the post's `∑_{i,j} w_ij (1 - x_i x_j)`
  (ordered pairs), which equals `xᵀ L x` for `x ∈ {-1,1}ⁿ`.
* To compare the relaxations as relaxations of max-cut we compare the upper bounds they give
  on this objective: `n · val(A')` (since `xᵀ x = n` for sign vectors) and `∑ w_ij - val(B')`
  (since the objective is `∑ w_ij - W • x xᵀ`). Question 1 asks whether these differ for
  some weighted graph. `val(A')` is an `sSup` and `val(B')` an `sInf` over the feasible sets.
* Question 2 asks for a constant `α > 0` with: for every weighted graph, every dominant
  eigenvector `v` of `L` (an eigenvector for the largest eigenvalue) with no zero entry,
  the cut obtained by rounding `v` by signs has objective at least `α` times the objective of
  every cut. The guarantee is required for every such `v`, since the procedure takes an
  arbitrary dominant eigenvector.
-/

namespace OMA.S_mo_459060

open Matrix

/-- `w` is the weight matrix of a weighted graph on `n` vertices:
symmetric, nonnegative, no loops. -/
def IsWeightedGraph {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i, w i i = 0)

/-- The graph Laplacian `L = D - W`, `D` the diagonal matrix of weighted degrees. -/
def laplacian {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, w i j) - w

/-- The max-cut objective of the post, `∑_{i,j} w_ij (1 - x_i x_j)`. -/
def cutValue {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (1 - x i * x j)

/-- `x ∈ {-1, 1}ⁿ`. -/
def IsSignVector {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, x i = 1 ∨ x i = -1

/-- The upper bound on max-cut given by relaxation (A'): for `x ∈ {-1,1}ⁿ` one has
`xᵀ L x = n · (xᵀ L x / xᵀ x)`, so max-cut is at most `n` times the value of (A'). -/
noncomputable def eigenvalueBound {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) * sSup ((fun x : Fin n → ℝ => (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x)) '' {x | x ≠ 0})

/-- The upper bound on max-cut given by relaxation (B'): the objective equals
`∑ w_ij - W • X` for `X = x xᵀ`, so max-cut is at most `∑ w_ij` minus the value of (B'). -/
noncomputable def sdpBound {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, ∑ j, w i j) -
    sInf ((fun X : Matrix (Fin n) (Fin n) ℝ => ∑ i, ∑ j, w i j * X i j) ''
      {X | (∀ i, X i i = 1) ∧ X.PosSemidef})

/-- `v` is an eigenvector of the Laplacian for its largest eigenvalue. -/
def IsDominantEigenvector {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ ∃ μ : ℝ, laplacian w *ᵥ v = μ • v ∧
    ∀ (ν : ℝ) (u : Fin n → ℝ), u ≠ 0 → laplacian w *ᵥ u = ν • u → ν ≤ μ

/-- Rounding each entry to `+1` or `-1` according to its sign. -/
noncomputable def signRound {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if 0 < v i then 1 else -1

/-- Question 1: (A') and (B') are different relaxations: for some weighted graph the
max-cut bounds they give differ. -/
def Question1 : Prop :=
  ∃ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), IsWeightedGraph w ∧ eigenvalueBound w ≠ sdpBound w

/-- Question 2: rounding a dominant eigenvector of `L` (with no zero entry) by signs has a
constant approximation ratio `α > 0` for max-cut. -/
def Question2 : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), IsWeightedGraph w →
    ∀ v : Fin n → ℝ, IsDominantEigenvector w v → (∀ i, v i ≠ 0) →
      ∀ y : Fin n → ℝ, IsSignVector y → α * cutValue w y ≤ cutValue w (signRound v)

theorem main : Question1 ∧ ¬ Question2 := by
  sorry

end OMA.S_mo_459060
