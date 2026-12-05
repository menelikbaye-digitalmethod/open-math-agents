import Mathlib

/-!
# A276656: Nearest integer to the inverse factorial of exp(n).

Source: https://oeis.org/A276656
Credit: @journeyseeker29-dotcom

The entry defines a(n) as the nearest integer to the inverse of the factorial
function, evaluated at exp(n). It then conjectures that

  Limit_{n->oo} (Im(zetazero(n))/(2*Pi)) / a(n) = 1,

and immediately clarifies: in other words, the non-rounded inverse factorial of
exp(n) is asymptotic to the imaginary part of the n-th Riemann zeta zero,
divided by 2*Pi. We state both forms (they agree once the inverse factorial
tends to infinity). Zeta zeros are the nontrivial ones, enumerated in increasing
order of positive imaginary part. The inverse factorial of y is the least
nonnegative real x with Gamma(x+1) >= y, which inverts x! on the increasing
branch.
-/

open Filter Topology

namespace OMA.S_oeis_a276656

/-- A nontrivial zero of the Riemann zeta function (excluding the trivial zeros
at the negative even integers). -/
def IsNontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ ∀ n : ℕ, s ≠ -2 * (n + 1)

/-- Positive imaginary parts of nontrivial zeros. -/
def zetaZeroImags : Set ℝ :=
  {t | 0 < t ∧ ∃ σ : ℝ, IsNontrivialZetaZero (σ + t * Complex.I)}

/-- The imaginary part of the n-th nontrivial zero in the upper half-plane,
indexed from 0. -/
noncomputable def nthZetaImag (n : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ (n : ENat) < (zetaZeroImags ∩ Set.Iio t).encard}

/-- Inverse of the factorial, as the least nonnegative `x` with `Gamma(x+1) ≥ y`. -/
noncomputable def invFactorial (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ y ≤ Real.Gamma (x + 1)}

/-- The sequence a(n) of the entry: nearest integer to invFactorial(exp n). -/
noncomputable def a (n : ℕ) : ℝ :=
  (round (invFactorial (Real.exp (n : ℝ))) : ℝ)

/-- The recorded conjecture, in both the rounded form of the displayed limit and
the non-rounded asymptotic given in the following sentence. -/
theorem main :
    Tendsto (fun n : ℕ => nthZetaImag n / (2 * Real.pi) / a n) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ =>
          nthZetaImag n / (2 * Real.pi) / invFactorial (Real.exp (n : ℝ)))
        atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a276656
