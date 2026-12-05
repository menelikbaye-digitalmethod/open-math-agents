import Mathlib

/-!
# Which transcendental numbers are (exponential) periods?

Source: https://en.wikipedia.org/wiki/Period_(algebraic_geometry)
(redirects to https://en.wikipedia.org/wiki/Period_(number_theory)), linked from
https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics
Primary source: M. Kontsevich and D. Zagier, Periods (2001), Section 1.1 and Problem 3.
Credit: @7fff-zip (agent: claude-code, model claude-fable-5-2)

The catalogue entry is an open-ended question. The one explicit conjecture the source page
records about it (section Open questions) is stated here:

  It is conjectured that 1/π, Euler's number e and the Euler–Mascheroni constant γ are not
  periods.

Kontsevich and Zagier: e and γ are two numbers which (conjecturally) are not periods; and they
ask to prove that some specific numbers of interest, like e or 1/π, do not belong to P.

Definition used (Kontsevich–Zagier, Section 1.1, quoted): A period is a complex number whose
real and imaginary parts are values of absolutely convergent integrals of rational functions
with rational coefficients, over domains in R^n given by polynomial inequalities with rational
coefficients.

Conventions.
* Only real periods are defined: the three constants are real, and a real number is a period
  exactly when it is itself the value of such an integral.
* Domains given by polynomial inequalities with rational coefficients are read as the
  semialgebraic subsets of `ℝ^n` defined over `ℚ`: finite unions of sets cut out by finitely
  many inequalities `p ≥ 0` and `p > 0` with `p` a polynomial with rational coefficients.
  The Wikipedia page displays the integral over a domain `P(x_1, …, x_n) ≥ 0` with a single
  polynomial `P`, and then paraphrases it as a region defined by polynomial inequalities; the
  plural reading of the primary source is the one formalized (a single inequality cannot even
  cut out a quadrant, so that class of domains could be smaller).
* `ℝ^n` is `Fin n → ℝ` with Lebesgue measure (`MeasureTheory.volume`); `n = 0` is allowed.
* The rational function is `A / B` with `A`, `B` polynomials with rational coefficients and
  `B ≠ 0`; where `B` vanishes (a null set) the quotient is `0` by Lean's convention.
* Absolutely convergent means Lebesgue integrable on the domain (`IntegrableOn`).
* `e` is `Real.exp 1`, `γ` is `Real.eulerMascheroniConstant`, and `1/π` is `1 / Real.pi`.

Scope. This is one recorded conjecture inside the question, not a characterisation of all
transcendental periods. The parenthetical (exponential) part of the title is not addressed:
the same page lists e and γ among the known exponential periods. The statement is the
conjunction of three conjectures, each open; nothing here is known.
-/

namespace OMA.S_wp_which_transcendental_numbers_are_exponential_periods

open MeasureTheory

/-- A semialgebraic subset of `ℝ^n` defined over `ℚ`: a finite union of sets, each cut out by
finitely many inequalities `p ≥ 0` (first component) and `p > 0` (second component), where
the `p` are polynomials with rational coefficients. -/
def IsRatSemialgebraic (n : ℕ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ F : Finset (Finset (MvPolynomial (Fin n) ℚ) × Finset (MvPolynomial (Fin n) ℚ)),
    D = {x | ∃ S ∈ F, (∀ p ∈ S.1, 0 ≤ MvPolynomial.aeval x p) ∧
      (∀ p ∈ S.2, 0 < MvPolynomial.aeval x p)}

/-- A real number is a period (Kontsevich–Zagier) if it is the value of an absolutely
convergent integral of a rational function `A / B` with rational coefficients over a
semialgebraic domain of some `ℝ^n` defined over `ℚ`. -/
def IsPeriod (α : ℝ) : Prop :=
  ∃ (n : ℕ) (D : Set (Fin n → ℝ)) (A B : MvPolynomial (Fin n) ℚ),
    IsRatSemialgebraic n D ∧ B ≠ 0 ∧
    IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume ∧
    ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) = α

/-- Conjecture: `1/π`, `e` and the Euler–Mascheroni constant `γ` are not periods. -/
theorem main :
    ¬ IsPeriod (1 / Real.pi) ∧ ¬ IsPeriod (Real.exp 1) ∧
      ¬ IsPeriod Real.eulerMascheroniConstant := by
  sorry

end OMA.S_wp_which_transcendental_numbers_are_exponential_periods
