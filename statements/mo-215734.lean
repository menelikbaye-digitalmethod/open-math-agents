import Mathlib

/-!
# Coupling Marginals of Distributions on the Sphere

Source: https://mathoverflow.net/questions/215734
Credit: @xor2k

The question (MathOverflow 215734) reads, in part:
  Given a distribution $P_X$ on $\mathbb{R}$, when does there exist a coupling (i.e. joint
  distribution) $P_{X^n}$ of $X_1,...,X_n$, each distributed according to $P_X$, such that
  $\sum X_i^2 = n$ almost surely?
  [...] E.g. Clearly $\mathbb{E}[X^2] = 1$, and $X^2 \leq n$ a.s., but given a random variable
  satisfying these properties, can I couple $n$ copies of them onto the sphere?

What is stated: the yes-or-no question of the last sentence, read as: for every `n` and every
probability distribution `P` on the real line with second moment `E[X^2] = 1` and `X^2 ≤ n`
almost surely, there are random variables `X_1, ..., X_n` on one probability space, each with
law `P`, such that `X_1^2 + ... + X_n^2 = n` almost surely. The first sentence asks for a
characterization (when does a coupling exist) and is not stated.

Conventions:
* A coupling is given by a probability space `(Ω, μ)` (with `Ω : Type`) and measurable maps
  `X i : Ω → ℝ` for `i : Fin n`; each `X i` has law `P` means `μ.map (X i) = P`.
* `E[X^2] = 1` is written `∫ x, x ^ 2 ∂P = 1`; in Lean the integral of a non-integrable function
  is `0`, so this hypothesis also says that `x ^ 2` is integrable.
* `X^2 ≤ n` almost surely is `∀ᵐ x ∂P, x ^ 2 ≤ n`.
* `n ≥ 1`, as for the sphere `√n S^(n-1)` of the question.
* No permutation invariance of the joint law is required; this is the weakest reading (a
  negative answer for it is a negative answer with that extra requirement too).
-/

namespace OMA.S_mo_215734

open MeasureTheory

/-- Every distribution `P` on `ℝ` with `E[X^2] = 1` and `X^2 ≤ n` almost surely admits a
coupling of `n` copies `X_1, ..., X_n` with `∑ X_i^2 = n` almost surely. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ P : Measure ℝ, IsProbabilityMeasure P →
      ∫ x, x ^ 2 ∂P = 1 → (∀ᵐ x ∂P, x ^ 2 ≤ (n : ℝ)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∃ X : Fin n → Ω → ℝ, (∀ i, Measurable (X i)) ∧ (∀ i, μ.map (X i) = P) ∧
          ∀ᵐ ω ∂μ, ∑ i, (X i ω) ^ 2 = (n : ℝ) := by
  sorry

end OMA.S_mo_215734
