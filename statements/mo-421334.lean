import Mathlib

/-!
# Eigenvalues of two positive-definite Toeplitz matrices

Source: https://mathoverflow.net/questions/421334
Credit: Sudharsan Rajendiran

For integers `1 < j < n`, consider the `2^j × 2^j` symmetric Toeplitz matrices
`M₁[x,y] = sin(π(x-y)/2^j) / (π(x-y))` and
`M₂[x,y] = (1/2^n) · sin(π(x-y)/2^j) / sin(π(x-y)/2^n)`.
The asker observed numerically and suspects that the largest eigenvalue of `M₂` is larger than
that of `M₁`, while every other eigenvalue of `M₂` is smaller than the corresponding eigenvalue of
`M₁`: `λ₁(M₂) > λ₁(M₁)` and `λₖ(M₂) < λₖ(M₁)` for `k > 1`. We state this suspicion.

Conventions: indices `x, y` range over `Fin (2^j)` (a Toeplitz matrix only depends on `x - y`).
On the diagonal both formulas are understood as their limit `x - y → 0`, which is `1 / 2^j`
for both matrices. Positive-definiteness (asserted in the question title) is not assumed;
numerically `M₂` is singular when `n = j + 1`, and the inequalities still hold there. Eigenvalues are listed with multiplicity in decreasing order via Mathlib's
`Matrix.IsHermitian.eigenvalues₀` (which is antitone), so `λ₁` is the entry with index `0`.
-/

namespace OMA.S_mo_421334

/-- The matrix `M₁` of size `2^j`: the prolate (sinc) kernel matrix. -/
noncomputable def M₁ (j : ℕ) : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ :=
  Matrix.of fun x y =>
    if x = y then 1 / (2 : ℝ) ^ j
    else Real.sin (Real.pi * (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)) / (2 : ℝ) ^ j) /
      (Real.pi * (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)))

/-- The matrix `M₂` of size `2^j` with parameter `n`: the periodic (Dirichlet-type) kernel. -/
noncomputable def M₂ (j n : ℕ) : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ :=
  Matrix.of fun x y =>
    if x = y then 1 / (2 : ℝ) ^ j
    else (1 / (2 : ℝ) ^ n) *
      (Real.sin (Real.pi * (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)) / (2 : ℝ) ^ j) /
        Real.sin (Real.pi * (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)) / (2 : ℝ) ^ n))

theorem main :
    ∀ (j n : ℕ), 1 < j → j < n →
      ∀ (h₁ : (M₁ j).IsHermitian) (h₂ : (M₂ j n).IsHermitian),
        ∀ k : Fin (Fintype.card (Fin (2 ^ j))),
          (k.val = 0 → h₁.eigenvalues₀ k < h₂.eigenvalues₀ k) ∧
          (0 < k.val → h₂.eigenvalues₀ k < h₁.eigenvalues₀ k) := by
  sorry

end OMA.S_mo_421334
