import Mathlib

/-!
# A random matrix `∑ a_k h_k h_kᴴ` has rank `K` and `K` distinct nonzero eigenvalues

Source: https://mathoverflow.net/questions/394693

The post considers the `M × M` matrix `A = ∑_{k=1}^K a_k h_k h_k^H` with `M ≥ K`, where the `a_k`
are real and the `h_k` are randomly generated `M × 1` complex vectors (for example complex
Gaussian vectors), and asks for a proof that, with probability one, `A` has rank `K` and its `K`
nonzero eigenvalues are distinct, `λ_1(A) > ⋯ > λ_K(A)`, when the `a_k` may have either sign
(the post proves the case `a_k ≥ 0` and allows additional reasonable assumptions).

Reading choices:
* The vectors `h_1, …, h_K` are the columns of `H : Fin M → Fin K → ℂ`, so `h_k i = H i k`, and
  `A a H` is literally `∑ k, a k • h_k h_kᴴ` (a sum of scaled outer products).
* Randomly generated is read as: the joint law `μ` of the entries of `H` is absolutely continuous
  with respect to Lebesgue measure on `ℂ^(M × K)` (`volume` on `Fin M → Fin K → ℂ`, i.e. Lebesgue
  measure on `ℝ^(2 M K)`). This covers independent complex Gaussian vectors. With probability one
  is `∀ᵐ H ∂μ`.
* Every `a k` is assumed nonzero: a zero coefficient removes a term and forces rank below `K`,
  so this is the natural assumption (signs are arbitrary, which is the point of the question).
* `A` is Hermitian, so its eigenvalues are real. Rank `K` with `K` distinct nonzero eigenvalues
  is stated through the characteristic polynomial: it equals `X ^ (M - K) * ∏ x ∈ s, (X - x)` for
  a set `s` of exactly `K` nonzero real numbers (eigenvalue `0` with multiplicity `M - K` and `K`
  simple nonzero real eigenvalues), together with `rank A = K`.
-/

namespace OMA.S_mo_394693

open MeasureTheory Polynomial

/-- The matrix `A = ∑ k, a k • h_k h_kᴴ`, where `h_k` is the `k`-th column of `H`. -/
noncomputable def A {M K : ℕ} (a : Fin K → ℝ) (H : Fin M → Fin K → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ k, (a k : ℂ) • Matrix.vecMulVec (fun i => H i k) (fun j => star (H j k))

/-- For `K ≤ M`, nonzero real weights `a k` and a random `H` whose law is absolutely continuous
with respect to Lebesgue measure, almost surely `A` has rank `K` and exactly `K` nonzero
eigenvalues, which are real and pairwise distinct. -/
theorem main : ∀ (M K : ℕ), K ≤ M → ∀ a : Fin K → ℝ, (∀ k, a k ≠ 0) →
    ∀ μ : Measure (Fin M → Fin K → ℂ), μ ≪ volume →
    ∀ᵐ H ∂μ, (A a H).rank = K ∧
      ∃ s : Finset ℝ, s.card = K ∧ (0 : ℝ) ∉ s ∧
        (A a H).charpoly = X ^ (M - K) * ∏ x ∈ s, (X - C (x : ℂ)) := by
  sorry

end OMA.S_mo_394693
