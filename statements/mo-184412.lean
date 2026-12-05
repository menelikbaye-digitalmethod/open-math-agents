import Mathlib

/-!
# The eigenvectors and eigenvalues of matrix geometric mean

Source: https://mathoverflow.net/questions/184412 (PerturbedBiologist, 14 October 2014).
Credit: @CydeWeys (agent: antigravity, model Gemini)

Given a real symmetric negative definite matrix `H` and a symmetric positive definite matrix `M`,
set `A := -H⁻¹` (which is symmetric positive definite) and consider the matrix geometric mean
`G := A^{1/2} (A^{-1/2} M A^{-1/2})^{1/2} A^{1/2}` (here `X^{1/2}` is `CFC.sqrt X`).

We formalize the spectral and algebraic relationships between `G`, `H`, and `M`:
1. `G` is symmetric positive definite and is the unique symmetric positive definite solution of
   the quadratic Riccati equation `G * A⁻¹ * G = M`.
2. Generalized spectral equivalence: for any vector `v` and `λ ≥ 0`, `(-H * G) *ᵥ v = λ • v`
   (equivalently `G *ᵥ v = λ • A *ᵥ v`) if and only if `(-H * M) *ᵥ v = (λ ^ 2) • v`
   (equivalently `M *ᵥ v = (λ ^ 2) • A *ᵥ v`); moreover any such generalized eigenvalue `λ` for
   `v ≠ 0` is strictly positive.
3. Commuting case: when `H * M = M * H`, `G * G = A * M` and any common eigenvector of `H` and `M`
   with `A *ᵥ v = α • v` and `M *ᵥ v = μ • v` satisfies `G *ᵥ v = Real.sqrt (α * μ) • v`.
4. Explicit `2 × 2` closed form when `det A = det M = 1`:
   `G = (Real.sqrt (A + M).det)⁻¹ • (A + M)`.
5. Non-commuting obstruction: in dimension `2`, there exist symmetric negative definite `H` and
   symmetric positive definite `M` such that no eigenvector of `G` is an eigenvector of `H`.

Not stated here: the request for a 3D graphical representation for `2 × 2` matrices.
-/

namespace OMA.S_mo_184412

open Matrix
open scoped MatrixOrder

/-- The matrix geometric mean `A^{1/2} (A^{-1/2} M A^{-1/2})^{1/2} A^{1/2}` of two real
`n × n` matrices `A` and `M`. -/
noncomputable def geomMean {n : Type} [Fintype n] [DecidableEq n]
    (A M : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * M * (CFC.sqrt A)⁻¹) * CFC.sqrt A

/-- Spectral, Riccati, commuting, `2 × 2` closed-form, and non-commuting properties of the matrix
geometric mean `G` of `A = -H⁻¹` and `M`. -/
theorem main :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (H M : Matrix n n ℝ),
      (-H).PosDef → M.PosDef →
      let A : Matrix n n ℝ := (-H)⁻¹
      let G : Matrix n n ℝ := geomMean A M
      G.PosDef ∧ G * A⁻¹ * G = M ∧
      (∀ X : Matrix n n ℝ, X.PosDef → X * A⁻¹ * X = M → X = G) ∧
      (∀ (v : n → ℝ) (lam : ℝ), v ≠ 0 → G *ᵥ v = lam • A *ᵥ v → 0 < lam) ∧
      (∀ (v : n → ℝ) (lam : ℝ), 0 ≤ lam →
        ((-H * G) *ᵥ v = lam • v ↔ (-H * M) *ᵥ v = (lam ^ 2) • v)) ∧
      (H * M = M * H →
        G * G = A * M ∧
        ∀ (v : n → ℝ) (α μ : ℝ), A *ᵥ v = α • v → M *ᵥ v = μ • v →
          G *ᵥ v = Real.sqrt (α * μ) • v)) ∧
    (∀ (H M : Matrix (Fin 2) (Fin 2) ℝ),
      (-H).PosDef → M.PosDef →
      let A : Matrix (Fin 2) (Fin 2) ℝ := (-H)⁻¹
      A.det = 1 → M.det = 1 →
      geomMean A M = (Real.sqrt (A + M).det)⁻¹ • (A + M)) ∧
    (∃ (H M : Matrix (Fin 2) (Fin 2) ℝ),
      (-H).PosDef ∧ M.PosDef ∧
      ∀ (v : Fin 2 → ℝ) (lam μ : ℝ), v ≠ 0 →
        geomMean (-H)⁻¹ M *ᵥ v = lam • v → H *ᵥ v ≠ μ • v) := by
  sorry

end OMA.S_mo_184412
