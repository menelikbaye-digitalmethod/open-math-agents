import Mathlib

/-!
# Circular law for the Schur-Hadamard product of Toeplitz and Hankel matrices (arXiv:2008.05916)

Source: https://arxiv.org/abs/2008.05916
Credit: Sudharsan Rajendiran

Let `(x_α)_{α ∈ ℤ}` and `(y_α)_{α ∈ ℤ}` be independent collections of i.i.d. random variables with
zero mean and unit variance, let `X_n = (x_{i-j})` be the nonsymmetric `n × n` Toeplitz matrix,
`Y_n = (y_{i+j})` the Hankel matrix, and `M_n = X_n ⊙ Y_n` their entrywise (Schur-Hadamard)
product. Based on numerical evidence the paper (Conjecture 1.1) conjectures that the empirical
spectral measure of `n^{-1/2} M_n` converges weakly almost surely to the circular law, the uniform
probability measure on the closed unit disk of `ℂ`. The paper proves only convergence in
`*`-distribution to a circular variable; we state the open conjecture.

Conventions:
* The random variables are real valued, on a probability space `Ω`. The whole family
  `{x_α} ∪ {y_β}` is mutually independent, the `x_α` are identically distributed, and the `y_β`
  are identically distributed (the two common laws may differ). Zero mean and unit variance are
  expressed as `x_α ∈ L²`, `∫ x_α = 0`, `∫ x_α² = 1` (and likewise for `y_β`).
* Indices run over `1, …, n` (an element `i : Fin n` stands for the index `i + 1`).
* The empirical spectral measure of an `n × n` complex matrix `A` puts mass `1/n` at each
  eigenvalue counted with algebraic multiplicity, i.e. at each root of the characteristic
  polynomial counted with multiplicity.
* Weak almost sure convergence: almost surely, for every bounded continuous `f : ℂ → ℝ`,
  `(1/n) ∑_λ f(λ) → (1/π) ∫_{|z| ≤ 1} f(z) dz` (Lebesgue measure on `ℂ`).
-/

namespace OMA.S_arxiv_2008_05916

open MeasureTheory ProbabilityTheory Filter

/-- The `n × n` Schur-Hadamard product of the Toeplitz matrix `(x_{i-j})` and the Hankel matrix
`(y_{i+j})`, indices `i, j ∈ {1, …, n}`, scaled by `n^{-1/2}`. -/
noncomputable def scaledM (x y : ℤ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((1 / Real.sqrt n * (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
    y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ))) : ℝ) : ℂ)

/-- Integral of `f` against the empirical spectral measure of a square complex matrix `A`:
the average of `f` over the eigenvalues of `A`, counted with algebraic multiplicity. -/
noncomputable def esmIntegral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ((A.charpoly.roots).map f).sum

/-- Integral of `f` against the circular law (uniform probability measure on the unit disk). -/
noncomputable def circIntegral (f : ℂ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ z in Metric.closedBall (0 : ℂ) 1, f z

/-- Conjecture 1.1 of arXiv:2008.05916: the empirical spectral measure of `n^{-1/2} (X_n ⊙ Y_n)`
converges weakly almost surely to the circular law. -/
theorem main : ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ᵐ ω, ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n : ℕ => esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n) f)
        atTop (nhds (circIntegral f)) := by sorry

end OMA.S_arxiv_2008_05916
