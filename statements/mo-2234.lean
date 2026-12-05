import Mathlib

namespace OMA.S_mo_2234

/-!
MathOverflow 2234, "Reduction of error in orthogonal matching pursuit"
(https://mathoverflow.net/questions/2234).

"Let y be a n-vector, X a n-by-p matrix of full rank (p < n) ... let H_C be a projection matrix
defined by the columns of X indexed by the set C ⊂ {1, ..., p} of cardinality k, i.e.
H_C = X_C (X_C' X_C)^{-1} X_C'. Squared error using columns indexed by C can be computed as
RSS(C) := y'(I_n - X_C)y ... Next, the procedure selects the column of X (say column j) that is not
in C, so that RSS(C ∪ {j}) is minimized over j. Let D := C ∪ {j}. My question is how to rigorously
show that
RSS(C) - RSS(D) = ‖((X_j'X_j)^{-1} (I_n - H_C) X_j X_j' (I_n - H_C)')(I_n - H_C)y‖^2 ?"

Formalization: real matrices, columns indexed by `Fin p`; "full rank" is linear independence of the
columns. In the definition of RSS the `n × k` matrix `X_C` cannot be subtracted from `I_n`; we read
it as the projection `H_C` just defined, `RSS(C) = y'(I_n - H_C)y`. `X_j'X_j` is the scalar
`‖X_j‖²`, and `‖·‖²` is the Euclidean squared norm. `main` is the displayed identity, for every such
`X, y, C` and every minimizing `j ∉ C`, as written. It is false as written (for instance n = 3,
p = 2, X = [e₁, e₁ + e₂], y = e₂, C = {1}, j = 2: the left side is 1, the right side is 1/4);
the correct normalization is ‖(I_n - H_C)X_j‖² in place of X_j'X_j, as derived in the answer.
-/

/-- The columns of `X` indexed by `C`. -/
def XC {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (C : Finset (Fin p)) :
    Matrix (Fin n) C ℝ :=
  fun i c => X i c

/-- `H_C = X_C (X_C' X_C)^{-1} X_C'`. -/
noncomputable def H {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (C : Finset (Fin p)) :
    Matrix (Fin n) (Fin n) ℝ :=
  XC X C * (Matrix.transpose (XC X C) * XC X C)⁻¹ * Matrix.transpose (XC X C)

/-- `RSS(C) = y'(I_n - H_C)y`. -/
noncomputable def RSS {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (C : Finset (Fin p)) : ℝ :=
  dotProduct y (Matrix.mulVec (1 - H X C) y)

/-- The vector `((X_j'X_j)^{-1} (I_n - H_C) X_j X_j' (I_n - H_C)')(I_n - H_C) y`. -/
noncomputable def V {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (C : Finset (Fin p)) (j : Fin p) : Fin n → ℝ :=
  let Xj : Fin n → ℝ := fun i => X i j
  Matrix.mulVec
    ((dotProduct Xj Xj)⁻¹ •
      ((1 - H X C) * Matrix.vecMulVec Xj Xj * Matrix.transpose (1 - H X C)))
    (Matrix.mulVec (1 - H X C) y)

theorem main : ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
    p < n → LinearIndependent ℝ (Matrix.transpose X) →
    ∀ (C : Finset (Fin p)) (j : Fin p), j ∉ C →
      (∀ j' : Fin p, j' ∉ C → RSS X y (insert j C) ≤ RSS X y (insert j' C)) →
      RSS X y C - RSS X y (insert j C) = dotProduct (V X y C j) (V X y C j) := by
  sorry

end OMA.S_mo_2234
