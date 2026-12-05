import Mathlib

/-!
# Infinite sum of random variables: subtle convergence question?

Source: https://mathoverflow.net/questions/29563
Credit: @xor2k

The question (quoted from the post, formulas in plain text):

  I have a sequence Xj of random variables, each of which individually is uniformly
  distributed on the unit circle in the complex plane, and a corresponding sequence cj of
  positive coefficients. My sequence of coefficients has the property that sum c_j^2
  converges but sum c_j diverges.
  Note that I am not assuming that the Xj are independent. What I do know about the
  variables is this: any odd-index one X_{2j-1} is independent from any finite collection of
  other X_i. In other words, all the odd-index ones are independent of one another and of the
  even-index ones, but there might be dependences among the even-index ones.
  I want to write down three other random variables:
  A = sum_{j>=1} c_j X_j, B_1 = sum_{j>=1} c_{2j-1} X_{2j-1}, B_2 = sum_{j>=1} c_{2j} X_{2j}.
  That B1 is a well-defined random variable is no problem: since the X2j-1 are all
  independent, the sum defining B1 exists almost surely thanks to the l^2-convergence of
  the cj.
  There is no immediate reason to think that A itself is a well-defined random variable;
  however, in my situation, I have extra information that ensures that A really is
  well-defined.
  So my two questions (finally) are these:
  Is the above information enough to prove that B2 is a well-defined random variable?
  Is the above information enough to prove that B1 and B2 are independent?

Both questions are stated, as one conjunction (expected answer: yes to both).

Reading choices:
* The sample space is any type `Ω : Type` with a probability measure `P`.
* Indices start at 1 as in the post: `X j`, `c j` for `j >= 1`; the values at index 0 are
  not used and nothing is assumed about them.
* Each `X j` (j >= 1) is a measurable complex random variable on a probability space whose
  law is the uniform law on the unit circle, the image of the normalized Lebesgue measure on
  `(0, 2 pi]` under `t |-> exp (i t)`. The coefficients are real with `c j > 0` for `j >= 1`,
  `sum c_j^2` converges and `sum c_j` diverges (`not Summable c`).
* The independence hypothesis is taken literally: for every `j >= 1` and every finite set
  `F` of indices `>= 1` not containing `2j-1`, the variable `X (2j-1)` is independent
  (`IndepFun`) of the random vector `(X i)_{i in F}`.
* A series is the limit of its truncated sums in the given order (sum over `j = 1..N`,
  `N -> infinity`). 'A is well-defined' is read as: the truncated sums of A converge almost
  surely. The almost sure convergence of the truncated sums of B1, which the post states as
  known ('no problem'), is taken as a hypothesis; it follows from the other hypotheses by
  Kolmogorov's convergence theorem, so this hypothesis is redundant and does not change
  the claim.
* 'B2 is a well-defined random variable' is read as: the truncated sums of B2 converge
  almost surely.
* The random variables B1 and B2 are defined pointwise as `limUnder atTop` of the truncated
  sums (the limit where it exists, an arbitrary fixed value elsewhere); they are measurable,
  and any other version agrees with them almost surely, which does not affect independence.
  'B1 and B2 are independent' is `IndepFun (B1 X c) (B2 X c) P`.
* No numerical test is meaningful here (a measure-theoretic claim).

Disclosure: answer 29906 on the source page (unaccepted) asserts yes for the second
question with a one-line sketch (independence of the sigma-algebras of the odd and of the
even variables); answer 33679 (unaccepted) discusses the pi-system argument. The dump used
ends in April 2024; later answers were not available.
-/

namespace OMA.S_mo_29563

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*}

/-- Truncated sum `sum_{j=1}^N c_j X_j` of the series A. -/
noncomputable def sA (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, (c j : ℂ) * X j ω

/-- Truncated sum `sum_{j=1}^N c_{2j-1} X_{2j-1}` of the series B1. -/
noncomputable def sB1 (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, (c (2 * j - 1) : ℂ) * X (2 * j - 1) ω

/-- Truncated sum `sum_{j=1}^N c_{2j} X_{2j}` of the series B2. -/
noncomputable def sB2 (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, (c (2 * j) : ℂ) * X (2 * j) ω

/-- The random variable B1: the limit of its truncated sums (where it exists). -/
noncomputable def B1 (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (ω : Ω) : ℂ :=
  limUnder atTop (fun N => sB1 X c N ω)

/-- The random variable B2: the limit of its truncated sums (where it exists). -/
noncomputable def B2 (X : ℕ → Ω → ℂ) (c : ℕ → ℝ) (ω : Ω) : ℂ :=
  limUnder atTop (fun N => sB2 X c N ω)

/-- The uniform distribution on the unit circle of the complex plane. -/
noncomputable def circleLaw : Measure ℂ :=
  (ProbabilityTheory.cond volume (Set.Ioc (0 : ℝ) (2 * Real.pi))).map
    (fun t : ℝ => Complex.exp (t * Complex.I))

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℂ) (c : ℕ → ℝ),
      (∀ j, 1 ≤ j → Measurable (X j)) →
      (∀ j, 1 ≤ j → P.map (X j) = circleLaw) →
      (∀ j, 1 ≤ j → 0 < c j) →
      Summable (fun j => c j ^ 2) →
      ¬ Summable c →
      (∀ j, 1 ≤ j → ∀ F : Finset ℕ, (∀ i ∈ F, 1 ≤ i) → 2 * j - 1 ∉ F →
        IndepFun (X (2 * j - 1)) (fun ω (i : F) => X i ω) P) →
      (∀ᵐ ω ∂P, ∃ a, Tendsto (fun N => sA X c N ω) atTop (𝓝 a)) →
      (∀ᵐ ω ∂P, ∃ b, Tendsto (fun N => sB1 X c N ω) atTop (𝓝 b)) →
      (∀ᵐ ω ∂P, ∃ b, Tendsto (fun N => sB2 X c N ω) atTop (𝓝 b)) ∧
        IndepFun (B1 X c) (B2 X c) P := by
  sorry

end OMA.S_mo_29563
