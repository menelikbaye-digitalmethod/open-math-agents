import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Why fixed-point elimination changes a generating-function iteration

Source: https://mathoverflow.net/questions/222365 (მამუკა ჯიბლაძე).
Credit: @diam5752. Mathematical argument and Lean formalization prepared with
ChatGPT/Codex (GPT-6 Astra Pro).

The source asks why replacing an intermediate iterate by a fixed-point identity
changes its diagonal specialization, how to repair the update, and why eliminating
in the other direction behaves differently. The statement gives the exact residual
identities, the diagonal invariant for every iteration, the repaired update, and
the equivalence of the original and opposite-elimination fixed-point equations.

All R_i are the source's explicit rational coefficients. Regular and RegularAt
exclude exactly the factors needed for their rational values and the two elimination
denominators. Fixed-point predicates are imposed only at nonsingular points, not
at Lean's totalized division values at poles. All real 0 < q < 1/4 are admissible.
The algebraic assertions hold over any field, hence also for the formal rational
parameter field.

The formal-series part proves that the first failed iterate cannot be represented
by a bivariate power series: its cleared denominator equation forces contradictory
linear coefficients. The exact rational-to-cleared-equation bridge is included.
The two formal q-series denominators have orders 2 and 0 respectively.

This statement does not assert an unproved convergence theorem or a closed form
for the generating function from the author's earlier combinatorial question.
-/

noncomputable section

namespace OMA.S_mo_222365

section Operators

def r0Numerator {A : Type*} [CommRing A] (z q : A) : A :=
  1 + q - q^2 - z*q - 2*z*q^2

def r0Denominator {A : Type*} [CommRing A] (z q : A) : A :=
  (1 - 3*q^2)*(1-z)*(1-2*q*z)

variable {K : Type*} [Field K]

def R0 (z q : K) : K := r0Numerator z q / r0Denominator z q
def R1 (z q : K) : K := (1-q) / ((1-z)*(1-2*q))
def R2 (z q : K) : K :=
  ((1+2*q)*(q-z)*(1-q*z)) / ((1-3*q^2)*(z-2*q)*(1-2*q*z))
def R3 (z q : K) : K :=
  (1-2*q^2) / ((1-2*q)*(1-3*q^2)*(z-2*q))

def a (z q : K) : K := q * R1 z q
def b (z q : K) : K := q^2 * R2 z q
def c (z q : K) : K := q^3 * R3 z q

def original (q : K) (f : K → K) (z : K) : K :=
  R0 z q + a z q * f q + b z q * f (q*z) + c z q * f (2*q^2)

def bad (q : K) (f : K → K) (z : K) : K :=
  R0 z q + a z q * f q + b z q * f (q*z) +
    c z q * (((1-a q q)*f q - R0 q q) / c q q)

def good (q : K) (f : K → K) (z : K) : K :=
  R0 z q + a z q * ((R0 q q + c q q * f (2*q^2)) / (1-a q q)) +
    b z q * f (q*z) + c z q * f (2*q^2)

def repaired (q : K) (f : K → K) (z : K) : K :=
  R0 z q + a z q * f q + b z q * f (q*z) +
    c z q * ((original q f q - R0 q q - a q q * f q) / c q q)

def Regular (q : K) : Prop :=
  q ≠ 0 ∧ 1-q ≠ 0 ∧ 1-2*q ≠ 0 ∧ 1-3*q^2 ≠ 0 ∧
    1-2*q^2 ≠ 0 ∧ 1-3*q ≠ 0

def RegularAt (q z : K) : Prop := 1-z ≠ 0 ∧ z-2*q ≠ 0 ∧ 1-2*q*z ≠ 0

def FixedOnRegular (op : K → (K → K) → K → K) (q : K) (f : K → K) : Prop :=
  ∀ z, RegularAt q z → op q f z = f z

end Operators

section Series

open MvPowerSeries

abbrev Series := MvPowerSeries (Fin 2) ℚ

def Q : Series := X 0
def Z : Series := X 1

def numerator0 (z q : Series) : Series := r0Numerator z q
def denominator0 (z q : Series) : Series := r0Denominator z q

def BadFirstSeries (f : Series) : Prop :=
  (Z-2*Q) * denominator0 Z Q * denominator0 Q Q * f =
    (Z-2*Q) * denominator0 Q Q * numerator0 Z Q +
      Q * denominator0 Z Q * numerator0 Q Q

def badDenominatorSeries : PowerSeries ℚ :=
  -(PowerSeries.X : PowerSeries ℚ)^2 *
    ((1-2*PowerSeries.X^2) * ((1-2*PowerSeries.X)*(1-3*PowerSeries.X^2))⁻¹)

def goodDenominatorSeries : PowerSeries ℚ :=
  (1-3*PowerSeries.X) * (1-2*PowerSeries.X)⁻¹

end Series

theorem main :
    (∀ (K : Type*) [Field K] (q : K), Regular q →
      (a q q = q/(1-2*q) ∧
        1-a q q = (1-3*q)/(1-2*q) ∧
        c q q = -q^2*((1-2*q^2)/((1-2*q)*(1-3*q^2)))) ∧
      (∀ (f : K → K) (z : K), RegularAt q z →
        bad q f z - original q f z =
          (c z q / c q q)*(f q-original q f q) ∧
        good q f z - original q f z =
          (a z q / (1-a q q))*(original q f q-f q) ∧
        repaired q f z = original q f z) ∧
      (∀ (f : K → K) (n : ℕ), ((bad q)^[n] f) q = f q) ∧
      (∀ f : K → K, FixedOnRegular original q f → FixedOnRegular bad q f) ∧
      (∀ f : K → K, FixedOnRegular good q f ↔ FixedOnRegular original q f) ∧
      (∀ z : K, RegularAt q z →
        (z-2*q)*r0Denominator z q*r0Denominator q q*bad q (fun _ => 0) z =
          (z-2*q)*r0Denominator q q*r0Numerator z q +
            q*r0Denominator z q*r0Numerator q q)) ∧
    (∀ q : ℝ, 0 < q → q < 1/4 → Regular q) ∧
    (¬ ∃ f : Series, BadFirstSeries f) ∧
    (badDenominatorSeries.order = 2 ∧ goodDenominatorSeries.order = 0) := by
  sorry

end OMA.S_mo_222365
