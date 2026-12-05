import Mathlib

/-!
# Does there exist a supersmooth non-polynomial function?

Source: https://mathoverflow.net/questions/182325
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (Joseph Van Name). A smooth function `f : ℝ → ℝ` is Lebesgue supersmooth if for every
real sequence `(a_n)`, `a_n f^(n)(x) → 0` for almost every `x`, and Baire supersmooth if for every
real sequence `(a_n)`, `a_n f^(n)(x) → 0` for all `x` outside a meager set. Is every Lebesgue
supersmooth function a polynomial? Is every Baire supersmooth function a polynomial?

The question records that both answers are no (Pietro Majer, in the comments, pointing to smooth
functions that are polynomial on each complementary interval of a Cantor set of measure zero; such a
function has `f^(n)(x) = 0` for all large `n` off the Cantor set, which is null and meager). The
question also asks two further open-ended questions (replacing null and meager by countable, and
higher dimensions), which are not formalized.

What is formalized: the two answered questions, as existence statements: there is a Lebesgue
supersmooth function that is not a polynomial, and there is a Baire supersmooth function that is not
a polynomial.

Conventions.
* Smooth is `ContDiff ℝ ∞`, and `f^(n)` is `iteratedDeriv n f`.
* Almost every is with respect to Lebesgue measure (`volume`); outside a meager set is the
  `residual ℝ` filter.
* `f` is a polynomial if `f x = p.eval x` for some `p : ℝ[X]` and all `x`.
-/

namespace OMA.S_mo_182325

open Filter Topology MeasureTheory Polynomial

/-- For every real sequence `a`, `a n * f^(n)(x) → 0` for almost every `x`. -/
def LebesgueSupersmooth (f : ℝ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, ∀ᵐ x, Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0)

/-- For every real sequence `a`, `a n * f^(n)(x) → 0` for all `x` outside a meager set. -/
def BaireSupersmooth (f : ℝ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, ∀ᶠ x in residual ℝ, Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0)

/-- `f` agrees with a real polynomial everywhere. -/
def IsPolynomialFun (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ x, f x = p.eval x

/-- Neither kind of supersmooth function needs to be a polynomial. -/
theorem main :
    (∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ LebesgueSupersmooth f ∧
      ¬ IsPolynomialFun f) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ BaireSupersmooth f ∧
      ¬ IsPolynomialFun f) := by
  sorry

end OMA.S_mo_182325
