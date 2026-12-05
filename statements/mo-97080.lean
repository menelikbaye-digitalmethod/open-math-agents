import Mathlib

/-!
# Similarity to a Laplacian and preservation of star-negative stability

Source: https://mathoverflow.net/questions/97080
Credit: @t1c1

With D = diag u, B = v w^T and alpha = w^T v, the question asks whether assuming that A is similar
to a Laplacian matrix suffices for implication 2 (A star-negative-stable, u nonnegative, then A D
star-negative-stable) and implication 5 (A star-negative-stable, alpha at most 0, then A + B
star-negative-stable). main states that it suffices for both.
Conventions: A is star-negative-stable when every complex root z of det (z I - A) = 0 is 0 or has
negative real part. A Laplacian, in the sign convention of the question (under which Laplacians
are star-negative-stable), has nonnegative off-diagonal entries and zero row sums and need not be
symmetric. A is similar to L when A P = P L for some invertible real P.
-/

namespace OMA.S_mo_97080

/-- `A` is star-negative-stable: every complex eigenvalue `z` of `A`, that is every root of
`det (z I - A) = 0`, is zero or has negative real part. -/
def StarNegStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (fun x : ℝ => (x : ℂ))).det = 0 →
    z = 0 ∨ z.re < 0

/-- `L` is the Laplacian of a nonnegatively weighted directed graph, in the sign convention of
the question (weights minus degrees): nonnegative off-diagonal entries and zero row sums. -/
def IsLaplacian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ L i j) ∧ ∀ i, ∑ j, L i j = 0

/-- `A` is similar over the reals to a Laplacian matrix. -/
def SimilarToLaplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ L P : Matrix (Fin n) (Fin n) ℝ, IsLaplacian L ∧ P.det ≠ 0 ∧ A * P = P * L

theorem main : ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℝ, SimilarToLaplacian A →
    (∀ u : Fin n → ℝ, StarNegStable A → (∀ i, 0 ≤ u i) →
      StarNegStable (A * Matrix.diagonal u)) ∧
    (∀ v w : Fin n → ℝ, StarNegStable A → w ⬝ᵥ v ≤ 0 →
      StarNegStable (A + Matrix.vecMulVec v w)) := by
  sorry

end OMA.S_mo_97080
