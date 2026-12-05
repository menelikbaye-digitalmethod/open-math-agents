import Mathlib

/-!
# MathOverflow 485964: ridge regression as a weighted average of the least squares fits on all subsets of the regressors

Source: https://mathoverflow.net/questions/485964 (Dejan Evisal, 2025, no answer).
`X` is an `n × k` real matrix (no separate intercept), `y` a vector in `ℝ^n` and `λ > 0`. The
question quotes the identity of E. E. Leamer and G. Chamberlain, A Bayesian interpretation of
pretesting, J. Roy. Statist. Soc. Ser. B 38 (1976), no. 1, 85-94
(https://www.jstor.org/stable/2984832):

  (XᵀX + λI)⁻¹ Xᵀy = ∑ over all subsets S of the k columns of
                        λ^(k - |S|) * det(X(S)ᵀX(S)) / det(XᵀX + λI) * β̂(S),

where `X(S)` is the `n × |S|` matrix of the columns of `X` with index in `S` and `β̂(S)` is the
ordinary least squares estimator that uses only those columns. The title calls the right-hand
side a weighted average, and the question reads the weights as the probabilities of a random
choice of submodel.

Status: this identity is a KNOWN result (Leamer and Chamberlain 1976), not an open problem. It is
stated here because the question is about it. What the question actually asks for, a
*structural* proof through determinantal point processes (a way of sampling the subset `S` with
exactly these probabilities), is a request for an explanation and not a proposition, so it is
not what `main` says. `main` is the identity itself, in the question's own normalisation,
together with the two facts that make the right-hand side a weighted average: every weight is
nonnegative and the weights add up to 1.

Encoding.
* `X : Matrix (Fin n) (Fin k) ℝ`, `y : Fin n → ℝ`, subsets are `S : Finset (Fin k)`; the sum runs
  over all `2^k` subsets, the empty one included, as in the question.
* `cols X S` is `X(S)`, with columns indexed by the elements of `S`.
* `ols Z y = (ZᵀZ)⁻¹ Zᵀ y` is least squares for an arbitrary design matrix `Z`, defined from the
  normal equations of `Z` alone; `subsetOLS X y S` is `ols (cols X S) y` written as a vector of
  length `k` with zeros at the coordinates outside `S` (the question adds the `β̂(S)` for
  different `S` to each other, so this padding is implicit there). The ridge estimator `ridge`
  is defined separately, by its own formula; neither side is defined through the other.
* `⁻¹` is Mathlib's matrix inverse, which is the zero matrix when the determinant is zero. So
  when the columns in `S` are linearly dependent (`X(S)ᵀX(S)` singular, least squares
  coefficients not unique) `subsetOLS X y S` is the zero vector; that convention does not
  matter, because the weight of such an `S` is `0`. For `S = ∅` the matrix `X(∅)ᵀX(∅)` is
  `0 × 0`, its determinant is `1`, the weight is `λ^k / det(XᵀX + λI)` and `subsetOLS` is `0`.
  No rank assumption on `X` is made, and `n < k` is allowed.
* `k - S.card` is a subtraction of natural numbers; it is exact because `S.card ≤ k`.
* `0 < lam` is the ridge assumption; it makes `XᵀX + λI` positive definite, so the left-hand
  side and the denominators are genuine.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_mo_485964

open Matrix

/-- `X(S)`: the `n × |S|` matrix made of the columns of `X` whose index lies in `S`. -/
def cols {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (S : Finset (Fin k)) :
    Matrix (Fin n) {j // j ∈ S} ℝ :=
  fun i j => X i j.1

/-- The ordinary least squares coefficient vector of `y` on a design matrix `Z`, from the normal
equations of `Z` alone: `(ZᵀZ)⁻¹ Zᵀ y`. -/
noncomputable def ols {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) : ι → ℝ :=
  (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)

/-- `β̂(S)`: the least squares coefficients of `y` on the columns of `X` in `S`, written as a
vector in `ℝ^k` with zeros at the coordinates outside `S`. -/
noncomputable def subsetOLS {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (S : Finset (Fin k)) : Fin k → ℝ :=
  fun j => if h : j ∈ S then ols (cols X S) y ⟨j, h⟩ else 0

/-- The ridge estimator `(XᵀX + λI)⁻¹ Xᵀ y`. -/
noncomputable def ridge {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    Fin k → ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- The weight of the submodel `S`: `λ^(k - |S|) det(X(S)ᵀX(S)) / det(XᵀX + λI)`. -/
noncomputable def weight {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ)
    (S : Finset (Fin k)) : ℝ :=
  lam ^ (k - S.card) * ((cols X S)ᵀ * cols X S).det /
    (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det

theorem main : ∀ (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (lam : ℝ), 0 < lam →
    (∀ S : Finset (Fin k), 0 ≤ weight X lam S) ∧
    ∑ S : Finset (Fin k), weight X lam S = 1 ∧
    ridge X y lam = ∑ S : Finset (Fin k), weight X lam S • subsetOLS X y S := by
  sorry

end OMA.S_mo_485964
