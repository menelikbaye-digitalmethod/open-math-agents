import Mathlib

/-!
# Spectral abscissa of symmetric matrix with skew-symmetric perturbation

Source: https://mathoverflow.net/questions/353230
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

A real symmetric matrix `A` has real eigenvalues, so its spectral abscissa `max Re σ(A)` is its
largest eigenvalue `ν`. The source perturbs `A` by a real skew-symmetric matrix `S`. It quotes the
perturbation bound for normal matrices (if `A` and `B` are normal and `‖A - B‖ = ε` in a unitarily
invariant norm, e.g. the Frobenius norm, then every eigenvalue of `A` is within `ε` of some eigenvalue
of `B`), applies it to `B = A + S`, and displays the conclusion: some eigenvalue `μ` of `A + S`
satisfies `|Re ν - Re μ| ≤ |ν - μ| ≤ ‖S‖`. It then asks for results that use the
symmetric/skew-symmetric structure rather than normality alone, expecting the distance to be smaller
still.

`main` states the displayed claim with `‖S‖` the spectral norm (operator 2-norm, largest singular
value): for every size `n`, every real symmetric `A`, every real skew-symmetric `S` and the largest
eigenvalue `ν` of `A`, some complex eigenvalue `μ` of `A + S` satisfies
`|ν - Re μ| ≤ |ν - μ| ≤ ‖S‖₂`. The source states its quoted bound for a general unitarily invariant
norm. Among unitarily invariant norms normalised by `‖diag(1, 0, …, 0)‖ = 1`, the spectral norm is
the smallest, so `main` is the displayed claim for all such norms at once.

What `main` leaves out:
* the claim for a single larger norm, such as the Frobenius norm (each of these is implied by `main`);
* the hoped-for sharper bound ("smaller still"), which the source does not quantify;
* the setting of the source's application (`A` an `N`-block matrix with `n × n` blocks and repeated
  eigenvalues, `S` block diagonal). The displayed claim is stated for all symmetric `A` and
  skew-symmetric `S`, and so is `main`.

Conventions.
* Matrices are real, indexed by `Fin n`. `Aᵀ = A` (`Matrix.IsSymm`) and `Sᵀ = -S`.
* `ν` is the largest eigenvalue of `A`: it has a nonzero real eigenvector, and every real eigenvalue
  of `A` is at most `ν`. For `n = 0` there is no eigenvalue, and the claim is vacuous.
* `μ` is an eigenvalue of `A + S` over `ℂ`: some nonzero complex vector `v` has
  `(A + S) v = μ v`, with `A + S` read as a complex matrix entrywise. `Re ν = ν`.
* `specNorm S` is the operator norm of `x ↦ S x` on Euclidean space `EuclideanSpace ℝ (Fin n)`.
-/

namespace OMA.S_mo_353230

open Matrix

/-- `ν` is a real eigenvalue of the real matrix `A`. -/
def IsRealEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = ν • v

/-- `μ` is a complex eigenvalue of the real matrix `M`. -/
def IsComplexEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ M.map Complex.ofReal *ᵥ v = μ • v

/-- The spectral norm (operator 2-norm, largest singular value) of a real square matrix: the
operator norm of `x ↦ S x` on Euclidean space. -/
noncomputable def specNorm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S‖

/-- For real symmetric `A`, real skew-symmetric `S` and the largest eigenvalue `ν` of `A`, some
complex eigenvalue `μ` of `A + S` satisfies `|Re ν - Re μ| ≤ |ν - μ| ≤ ‖S‖₂`. -/
theorem main : ∀ (n : ℕ) (A S : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ),
    A.IsSymm → Sᵀ = -S →
    IsRealEigenvalue A ν → (∀ ν' : ℝ, IsRealEigenvalue A ν' → ν' ≤ ν) →
    ∃ μ : ℂ, IsComplexEigenvalue (A + S) μ ∧
      |ν - μ.re| ≤ ‖(ν : ℂ) - μ‖ ∧ ‖(ν : ℂ) - μ‖ ≤ specNorm S := by
  sorry

end OMA.S_mo_353230
