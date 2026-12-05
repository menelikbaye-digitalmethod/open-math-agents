import Mathlib

/-! # Frobenius norms of Fourier coefficients of the symmetric group

Source: https://mathoverflow.net/questions/57906

The standard representation of shape `(n-1,1)` is realized on the
sum-zero subspace of the real permutation representation. The columns of
`U` are an orthonormal basis of that subspace: `Uᵀ U = 1` and `U Uᵀ = P`,
where `P` is the orthogonal projection onto it. Our Fourier convention is
`c • ∑ σ, f σ • ρ σ` (`c = 1` for the unnormalized convention).
-/
namespace OMA.S_mo_57906

open scoped BigOperators
open Matrix

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (f : Equiv.Perm (Fin n) → ℝ) (c : ℝ)
      (U : Matrix (Fin n) (Fin (n - 1)) ℝ),
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of (fun _ _ => (1 : ℝ) / n)
    Uᵀ * U = 1 → U * Uᵀ = P →
    let ρperm (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of (fun i j => if σ i = j then 1 else 0)
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j =>
      (∑ σ, if σ i = j then f σ else 0) - (∑ σ, f σ) / n)
    let fourier : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
      c • ∑ σ, f σ • (Uᵀ * ρperm σ * U)
    (∑ a, ∑ b, (fourier a b)^2) = c^2 * ∑ i, ∑ j, (B i j)^2 := by
  sorry

end OMA.S_mo_57906
