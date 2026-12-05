import Mathlib

/-!
# Is it possible to improve the order of convergence of averages of random variables if they are not identically distributed?

Source: https://mathoverflow.net/questions/193429
Credit: @xor2k

The question (MathOverflow 193429) reads, in part:
  Let X_n be a sequence of independent random variables (but not necessarily identically
  distributed) taking values in [-1,1] that have the following property:
  1) The average A_n := (X_1 + ... + X_n)/n converges in probability to 0, i.e. for every
  epsilon > 0, the probability that |A_n| > epsilon converges to 0.
  2) For some p, the distribution of n^p A_n converges to something non degenerate.
  3) The distribution of X_n converges to something non degenerate (ideally the uniform
  distribution, but not necessarily).
  Question 1: Is it possible for property 1) and 2) to hold and p to be something bigger
  than 1/2?
  Question 2: Is it possible for property 1), 2) and 3) to hold and p to be something bigger
  than 1/2?
  [...]
  Remark 1: The answer to Question 1 seems to be yes; take X_n to be infinite summable
  almost surely.

What is stated: the answer YES to Question 1. Question 2 is not stated.

Reading choices:
* The variables X_1, X_2, ... of the question are `X 0, X 1, ...`, so that
  A_n = `avg X n` = (X 0 + ... + X (n-1)) / n (for n = 0 the Lean value is 0, which does not
  matter for limits).
* Independence is mutual independence (`iIndepFun`); the values lie in [-1, 1] everywhere.
* Convergence in probability is `TendstoInMeasure` (the set where the distance is at least
  epsilon; equivalent to the strict version of the question).
* The distribution of n^p A_n converges: Mathlib's `TendstoInDistribution` (weak convergence of
  the laws as probability measures) to the law of some random variable Z; non degenerate means
  that the law of Z is not a Dirac measure.
* Added requirement, to exclude the trivial example X_1 a random sign and X_n = 0 for n > 1:
  no X_n is a.s. constant (the law of every X_n is not a Dirac measure). This only makes the
  existence claim stronger.
-/

namespace OMA.S_mo_193429

open MeasureTheory ProbabilityTheory Filter

/-- The average `A_n = (X_1 + ... + X_n) / n`, where the question's `X_k` is `X (k - 1)`. -/
noncomputable def avg {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

theorem main : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : ℕ → Ω → ℝ),
    (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧ (∀ n ω, X n ω ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ n, ∀ c : ℝ, P.map (X n) ≠ Measure.dirac c) ∧
    TendstoInMeasure P (avg X) atTop (fun _ => 0) ∧
    ∃ p : ℝ, 1 / 2 < p ∧ ∃ Z : Ω → ℝ,
      TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ p * avg X n ω) atTop Z (fun _ => P) P ∧
      ∀ c : ℝ, P.map Z ≠ Measure.dirac c := by
  sorry

end OMA.S_mo_193429
