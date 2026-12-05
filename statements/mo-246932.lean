import Mathlib

namespace OMA.S_mo_246932

abbrev Coordinates {n : ℕ} (d : Fin n → ℕ) := Σ i : Fin n, Fin (d i)

def blockMatrix {n : ℕ} {d : Fin n → ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (e : (i : Fin n) → Fin (d i) → ℝ) :
    Matrix (Coordinates d) (Coordinates d) ℝ :=
  Matrix.of fun u v => L u.1 v.1 * e u.1 u.2 * e v.1 v.2

/-- The spectrum, with multiplicities, is determined by the characteristic
polynomial of the small matrix whose column j is scaled by the squared
norm of e j. The powers of X record the difference in dimensions.
A real symmetric Laplacian has zero row sums and nonpositive off-diagonal
entries, and is positive semidefinite.
Source: https://mathoverflow.net/questions/246932 -/
theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
      (e : (i : Fin n) → Fin (d i) → ℝ),
      L.PosSemidef → (∀ i, ∑ j, L i j = 0) →
      (∀ i j, i ≠ j → L i j ≤ 0) →
      Polynomial.X ^ n * (blockMatrix L e).charpoly =
        Polynomial.X ^ (∑ i, d i) *
          (L * Matrix.diagonal (fun j => ∑ k, e j k ^ 2)).charpoly := by
  sorry

end OMA.S_mo_246932
