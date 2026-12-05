import Mathlib

/-!
# Simplex balls and a nonconvex spectral ball

Source: https://arxiv.org/abs/2609.08522, Lemma 2.5 and Example 3.2 (Houduo Qi, Haoning Wang
and Liping Zhang, "Rank-Adaptive and Linearly Convergent Frank-Wolfe Method over Spectrahedron
via Nonconvex Oracle")

Let `Δ_n` be the unit simplex in `ℝ^n`. The simplex ball of radius `d` centred at `x`
(Definition 2.4) is `Δ(x, d) = {(x - d·1) + n d λ : λ ∈ Δ_n}`.

Lemma 2.5: for `x ∈ Δ_n` and `d > 0`,
1. `Δ_n = Δ((1/n)·1, 1/n)`;
2. `Δ_n ∩ Δ(x, d) = Δ(x̄, d̄)` with `d̄ = (1/n) ∑ i, min (d, x_i)` and
   `x̄ = max (x, d·1) + (d̄ - d)·1` (coordinatewise maximum);
3. every `y ∈ Δ_n` with Euclidean distance `‖x - y‖ ≤ d` lies in `Δ(x, d)`.

The spectral ball (Definition 3.1) is `S(X, d) = {Q diag(μ) Qᵀ : Q orthogonal, μ ∈ Δ(λ(X), d)}`,
where `λ(X)` is the vector of eigenvalues of the symmetric matrix `X` in nonincreasing order.
Example 3.2: for `X₁ = diag(1, 0)` and `X₂ = diag(0, 1)`, both `X₁` and `X₂` belong to
`S(X₁, d)`, but their midpoint `I/2` does not when `d < 1/2`; so the spectral ball is not convex.

Modelling notes. Vectors are functions `Fin n → ℝ`, and the Euclidean norm of `x - y` is written
out as the square root of the sum of squares. The ordered eigenvalue vector `λ(X)` is described
by a spectral decomposition: an antitone `l` with `X = P diag(l) Pᵀ` for some orthogonal `P`.
Only these two proved results are stated, not the convergence theory of the paper.
-/

namespace OMA.S_arxiv_2609_08522

/-- The unit simplex `Δ_n`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The simplex ball `Δ(x, d) = {(x - d·1) + n d λ : λ ∈ Δ_n}` of Definition 2.4. -/
def simplexBall {n : ℕ} (x : Fin n → ℝ) (d : ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ l ∈ simplex n, z = fun i => (x i - d) + (n : ℝ) * d * l i}

/-- Orthogonal real matrices. -/
def IsOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.transpose * Q = 1 ∧ Q * Q.transpose = 1

/-- The spectral ball `S(X, d)` of Definition 3.1; `l` is the vector of eigenvalues of `X` in
nonincreasing order, given by a spectral decomposition `X = P diag(l) Pᵀ`. -/
def spectralBall {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Y | ∃ l : Fin n → ℝ, Antitone l ∧
    (∃ P, IsOrthogonal P ∧ X = P * Matrix.diagonal l * P.transpose) ∧
    ∃ Q, IsOrthogonal Q ∧ ∃ μ ∈ simplexBall l d, Y = Q * Matrix.diagonal μ * Q.transpose}

/-- Lemma 2.5 (the three properties of simplex balls) and Example 3.2 (the spectral ball of
`diag(1, 0)` contains `diag(1, 0)` and `diag(0, 1)` but not their midpoint when `d < 1/2`). -/
theorem main :
    (∀ (n : ℕ) (x : Fin n → ℝ) (d : ℝ), x ∈ simplex n → 0 < d →
      simplex n = simplexBall (fun _ => 1 / (n : ℝ)) (1 / (n : ℝ)) ∧
      simplex n ∩ simplexBall x d =
        simplexBall
          (fun i => max (x i) d + ((∑ j, min d (x j)) / (n : ℝ) - d))
          ((∑ j, min d (x j)) / (n : ℝ)) ∧
      ∀ y ∈ simplex n, Real.sqrt (∑ i, (x i - y i) ^ 2) ≤ d → y ∈ simplexBall x d) ∧
    (∀ d : ℝ, 0 < d →
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralBall !![1, 0; 0, 0] d ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∈ spectralBall !![1, 0; 0, 0] d ∧
      (d < 1 / 2 →
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∉ spectralBall !![1, 0; 0, 0] d)) := by
  sorry

end OMA.S_arxiv_2609_08522
