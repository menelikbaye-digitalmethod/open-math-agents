import Mathlib

/-!
# Comparing the measure of a semialgebraic projection with a rational

Source: https://mathoverflow.net/questions/101044 (Sidney Raffer, 2012-07-01; CC BY-SA).
Credit: @Toolbloxindex

For a set V in ℝⁿ given by finitely many integer polynomial equations and
inequalities, let W consist of the points of the closed unit box congruent
coordinatewise modulo 1 to points of V. I would like to know whether or not there is an algorithm for determining if a given rational number is equal to, greater than or less than the Lebesgue measure of $W$.

Conventions: The input gives a natural dimension n (including zero), a finite
conjunction of polynomial constraints, and a rational. An integer polynomial
is encoded by a list of monomials with integer coefficients and zero-based
natural exponent lists. The decoder uses the first n coordinates, treats
absent exponents as zero, and sums the terms in Mathlib's multivariate
polynomial ring. The bit pairs (false, false), (false, true), (true, false),
and (true, true) compare the polynomial value with zero by equality,
disequality, weak less-than, and strict less-than, respectively. Comparisons
of two polynomials use their difference in the appropriate order. Congruence
means the difference in each coordinate is an integer. Mathlib volume on
Fin n → ℝ is product Lebesgue measure, and its real value is used because W
is contained in the closed unit box. A single total Mathlib Computable function
must return none for equal, some true for greater, and some false for less.

Not stated here: Deciding whether W is the whole box, obtaining arbitrarily
accurate bounds on its measure, computing the measure of V itself, or the
bounded-input variant discussed in the answers.
-/

namespace OMA.S_mo_101044

open MeasureTheory

/-- A list of terms, each with an integer coefficient and a list of natural exponents. -/
abbrev PolynomialCode := List (ℤ × List ℕ)

/-- A finite system with each comparison encoded by two bits. -/
abbrev SystemCode := List ((Bool × Bool) × PolynomialCode)

/-- Decode the sum of the given monomials in the specified number of variables. -/
noncomputable def decodePolynomial (n : ℕ) (code : PolynomialCode) :
    MvPolynomial (Fin n) ℤ :=
  (code.map fun (coefficient, exponents) =>
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin n => exponents.getD i.val 0)
      coefficient).sum

/-- Interpret the comparison bits as equality, disequality, weak or strict inequality. -/
def satisfies (n : ℕ) (x : Fin n → ℝ) (constraint : (Bool × Bool) × PolynomialCode) :
    Prop :=
  let value := MvPolynomial.eval₂ (Int.castRingHom ℝ) x (decodePolynomial n constraint.2)
  match constraint.1 with
  | (false, false) => value = 0
  | (false, true) => value ≠ 0
  | (true, false) => value ≤ 0
  | (true, true) => value < 0

/-- The points of the closed unit box differing by an integer vector from a solution. -/
def projectedSet (n : ℕ) (system : SystemCode) : Set (Fin n → ℝ) :=
  { w | w ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧
    ∃ v : Fin n → ℝ, (∀ constraint ∈ system, satisfies n v constraint) ∧
      ∃ z : Fin n → ℤ, ∀ i, v i - w i = (z i : ℝ) }

theorem main :
    ∃ algorithm : ℕ × SystemCode × ℚ → Option Bool,
      Computable algorithm ∧
        ∀ (n : ℕ) (system : SystemCode) (q : ℚ),
          let m := (volume (projectedSet n system)).toReal
          match algorithm (n, system, q) with
          | none => (q : ℝ) = m
          | some true => (q : ℝ) > m
          | some false => (q : ℝ) < m := by
  sorry

end OMA.S_mo_101044
