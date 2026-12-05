import Mathlib
open MeasureTheory
/-!
Exact L1 projection of a discrete target law onto continuous-parameter mixtures
Source: https://mathoverflow.net/questions/37363
Credit: @jaredwilder

READING CHOICES:
- g is any probability distribution over all n in the naturals.
- f(x) is a probability distribution over the same natural outcomes for each
  real parameter x; each individual f(x,n) is continuous in x.
- A mixing law is a probability measure absolutely continuous relative to
  Lebesgue measure, equivalently an ordinary normalized mixing density.
- The objective is exactly the infinite sum of absolute discrepancies
  between g(n) and the integrals of f(x,n) under the mixing law.
- The question of finding an exactly minimizing mixture is interpreted as
  universal attainment of the L1 infimum for arbitrary continuous kernels.
- The result is FALSE even for two supported outcomes: g is a point mass at 0,
  and f(x,1)=1/(1+|x|) is strictly positive but tends to zero as |x| grows.
  Every mixing law has positive error and can be beaten by normalized
  Lebesgue measure restricted to a sufficiently distant unit interval.
- This addresses whether exact minimizers need exist; methods of approximate
  minimization remain possible. No compact-parameter assumption is inserted.
-/
namespace OMA.S_mo_37363
def IsProbSeq (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ (∑' n, p n) = 1

noncomputable def mixed (f : ℝ → ℕ → ℝ) (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x, f x n ∂μ

noncomputable def cost (g : ℕ → ℝ) (f : ℝ → ℕ → ℝ) (μ : Measure ℝ) : ℝ :=
  ∑' n, |g n - mixed f μ n|

theorem main : ∀ (g : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
    IsProbSeq g → (∀ x, IsProbSeq (f x)) →
    (∀ n, Continuous (fun x => f x n)) →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ≪ volume ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν ≪ volume →
        cost g f μ ≤ cost g f ν := by
  sorry
end OMA.S_mo_37363
