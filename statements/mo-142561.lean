import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi

/-!
# Two sets of independent Bernoulli random variables

Brendan McKay asks which extra conditions make the two normalized sums jointly
normal. Source: https://mathoverflow.net/questions/142561
Credit: @bacabyz

This is an open-ended request for a sufficient condition. We specify one:
after a possibly random relabeling of the second row, the pairs are iid.
The statement includes existence of a model with this property and, when
the covariance matrix is nonsingular, a counterexample under the original
hypotheses alone. No joint independence between the two given rows is assumed.
-/

namespace OMA.S_mo_142561

open Filter
open scoped BigOperators Topology

noncomputable section

abbrev Signs (n : ℕ) := Fin n → Bool
abbrev RowLaw (n : ℕ) := Signs n → Signs n → ℝ
abbrev Laws := (n : ℕ) → RowLaw n

def signValue (b : Bool) : ℝ := if b then 1 else -1

def rowSum {n : ℕ} (x : Signs n) : ℝ := ∑ i, signValue (x i)

/-- Each marginal is the uniform law on all sign vectors. This is equivalent
to independent fair signs in each row, and also normalizes the joint law.
The product expectation in the last clause is the covariance since both
single-coordinate means vanish. Only positive row sizes enter the hypotheses. -/
def SourceHypotheses (c : ℝ) (p : Laws) : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ x y, 0 ≤ p n x y) ∧
    (∀ x, (∑ y : Signs n, p n x y) = (1 / 2 : ℝ) ^ n) ∧
    (∀ y, (∑ x : Signs n, p n x y) = (1 / 2 : ℝ) ^ n) ∧
    (∀ i j : Fin n, (∑ x : Signs n, ∑ y : Signs n,
      p n x y * signValue (x i) * signValue (y j)) = c / (n : ℝ))

/-- A coupling of the observed rows x,y and a reordered second row z.
Its (x,z) marginal is the product of n identical two-sign laws. A single
pair with unbiased marginals and correlation c has mass (1 + c*x*z)/4. -/
def AdmitsIndependentPairing {n : ℕ} (c : ℝ) (p : RowLaw n) : Prop :=
  ∃ w : Signs n → Signs n → Signs n → ℝ,
    (∀ x y z, 0 ≤ w x y z) ∧
    (∀ x y, (∑ z : Signs n, w x y z) = p x y) ∧
    (∀ x z, (∑ y : Signs n, w x y z) =
      ∏ i : Fin n, ((1 + c * signValue (x i) * signValue (z i)) / 4)) ∧
    (∀ x y z, 0 < w x y z →
      ∃ σ : Equiv.Perm (Fin n), ∀ i, z i = y (σ i))

/-- The joint characteristic function of the two normalized row sums. -/
def sumsChar {n : ℕ} (p : RowLaw n) (s t : ℝ) : ℂ :=
  ∑ x : Signs n, ∑ y : Signs n,
    (p x y : ℂ) * Complex.exp
      (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt (n : ℝ) : ℝ) : ℂ))

/-- By the continuity theorem for characteristic functions, this is exactly
weak convergence to the centered bivariate Gaussian with unit variances and
covariance c. It also covers the singular Gaussian at c = 1. -/
def GaussianLimit (c : ℝ) (p : Laws) : Prop :=
  ∀ s t : ℝ, Tendsto (fun n : ℕ => sumsChar (p n) s t) atTop
    (𝓝 ((Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2) : ℝ) : ℂ))

theorem main :
    ∀ c : ℝ, 0 < c → c ≤ 1 →
      (∃ p : Laws, SourceHypotheses c p ∧
        ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) ∧
      (∀ p : Laws, SourceHypotheses c p →
        (∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) → GaussianLimit c p) ∧
      (c < 1 → ∃ p : Laws, SourceHypotheses c p ∧ ¬ GaussianLimit c p) := by
  sorry

end

end OMA.S_mo_142561
