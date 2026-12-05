import Mathlib

/-!
# Eigenvectors of Vandermonde-like matrices

Source: https://mathoverflow.net/questions/386307
Credit: @t1c1

For integer vectors x, y of length n + 1, V(x, y) has (i, j) entry x_i^(n-j) y_i^j, and S(a, b) is
the set of integer pairs (a', b') such that (1, ..., 1) is a right eigenvector of
V(a', b') V(a, b)⁻¹. The question asserts that for every M in GL_2(Z) the pair obtained by applying
M to each column (a_j, b_j) lies in S(a, b) (the trivial solutions). `main` states that assertion,
for every n and every a, b with V(a, b) invertible. Matrices are over ℚ (the entries are integers,
so an eigenvalue for the all-ones vector is rational); M in GL_2(Z) means det M is a unit of ℤ.
-/

namespace OMA.S_mo_386307

/-- The Vandermonde-type matrix `V(x, y)` of size `n + 1`, over `ℚ`: its `(i, j)` entry is
`x i ^ (n - j) * y i ^ j` for `0 ≤ i, j ≤ n`. -/
def V (n : ℕ) (x y : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => (x i : ℚ) ^ (n - (j : ℕ)) * (y i : ℚ) ^ (j : ℕ)

/-- `(a', b')` lies in `S(a, b)`: the all-ones vector is a right eigenvector of
`V(a', b') * V(a, b)⁻¹`. -/
def InS (n : ℕ) (a b a' b' : Fin (n + 1) → ℤ) : Prop :=
  ∃ μ : ℚ, Matrix.mulVec (V n a' b' * (V n a b)⁻¹) (fun _ => (1 : ℚ)) = μ • (fun _ => (1 : ℚ))

theorem main : ∀ (n : ℕ) (a b : Fin (n + 1) → ℤ), (V n a b).det ≠ 0 →
    ∀ M : Matrix (Fin 2) (Fin 2) ℤ, IsUnit M.det →
      InS n a b (fun j => M 0 0 * a j + M 0 1 * b j) (fun j => M 1 0 * a j + M 1 1 * b j) := by
  sorry

end OMA.S_mo_386307
