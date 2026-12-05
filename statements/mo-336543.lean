import Mathlib

/-!
# Linear independence of functions

Source: https://mathoverflow.net/questions/336543
Credit: @faddat

`Let x_1, x_2, ..., x_n ∈ R^d be points so that no one point is in the positive span of
another. That is, there is no pair of points x_i, x_j such that x_i = α x_j for a positive
scalar α. Also let φ : R → R be a function. I am interested in figuring out the most general
conditions on the nonlinearity φ such that the functions φ(w^T x_1), φ(w^T x_2), ...,
φ(w^T x_n) are linearly independent (viewed as functions of w ∈ R^d). While I'm after general
conditions under which this is true some simple examples which I would like to show this for
are φ(z) = log(1 + e^z), φ(z) = max(0, z) and φ(z) = 1/(1 + e^{-z}).`

In the comments the asker confirms that the points are arbitrary (`any choice of points
assumed not in co-radial position`), and that the hypothesis of the question is the one with a
positive scalar α (`α not necessarily positive unlike the question`).

Formalisation. Points are `x : Fin n → Fin d → ℝ` for arbitrary `n` and `d`.
`NoPositiveMultiple x` is the hypothesis of the question: for distinct indices `i, j` and every
real `α > 0`, `x i ≠ α • x j`. The function attached to `x i` is
`w ↦ φ (∑ k, w k * x i k)` (that is, `φ (wᵀ x_i)`) on `Fin d → ℝ`, and linear independence is
`LinearIndependent ℝ` of this family in the real vector space of functions `(Fin d → ℝ) → ℝ`.
`IndependentFor φ` says that the family is linearly independent for every admissible
configuration of points. The concrete claim the asker wants to show is `IndependentFor φ` for
the three listed nonlinearities (softplus, ReLU, logistic sigmoid), stated as a conjunction.
-/

namespace OMA.S_mo_336543

/-- No point is a positive multiple of another point. -/
def NoPositiveMultiple {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ α : ℝ, 0 < α → x i ≠ α • x j

/-- For every admissible configuration of points, the functions `w ↦ φ (wᵀ x_i)` are
linearly independent. -/
def IndependentFor (φ : ℝ → ℝ) : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ), NoPositiveMultiple x →
    LinearIndependent ℝ (fun i : Fin n => fun w : Fin d → ℝ => φ (∑ k, w k * x i k))

/-- The functions `φ (wᵀ x_i)` are linearly independent for softplus, ReLU and the sigmoid. -/
theorem main :
    IndependentFor (fun z => Real.log (1 + Real.exp z)) ∧
    IndependentFor (fun z => max 0 z) ∧
    IndependentFor (fun z => 1 / (1 + Real.exp (-z))) := by
  sorry

end OMA.S_mo_336543
