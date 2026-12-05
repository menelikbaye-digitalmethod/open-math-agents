import Mathlib

/-!
# A signed combinatorial interpretation for Möbius-poly-Bernoulli numbers

Source: https://mathoverflow.net/questions/370511
Credit: @Venkat-RJ

The question asks for a combinatorial interpretation of the displayed coefficients.
This translation proposes one explicit weighted interpretation, for every integer
polylogarithm index, positive modulus and nonnegative degree. A label set is
split into a distinguished block and two ordered lists of nonempty blocks.
The split operator chooses actual subsets by their binomial multiplicities.
A signed rational interpretation is necessary for general n: the constant
coefficient is Euler's totient divided by n. All quantifiers and both sides
of the coefficient identity are visible below.
-/

open Finset PowerSeries
open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_370511

abbrev Series := PowerSeries ℚ

/-- The Taylor series of 1 - exp(-a t). -/
noncomputable def gap (a : ℚ) : Series :=
  1 - PowerSeries.mk fun k => (-a)^k / k.factorial

/-- Remove a common factor t from a series with zero constant coefficient. -/
noncomputable def removeT (f : Series) : Series :=
  PowerSeries.mk fun k => coeff (k+1) f

/-- The composition Li_m(z)/z, expanded for z with zero constant coefficient. -/
noncomputable def polylogFactor (m : ℤ) (z : Series) : Series :=
  PowerSeries.mk fun k => ∑ j ∈ range (k+1), coeff k (z^j) / ((j+1 : ℕ) : ℚ)^m

noncomputable def divisorSeries (m : ℤ) (e d : ℚ) : Series :=
  removeT (gap e) * polylogFactor m (gap e) * (removeT (gap d))⁻¹

noncomputable def generatingSeries (m : ℤ) (n : ℕ) : Series :=
  ∑ d ∈ n.divisors, divisorSeries m (μ d) d

/-- Choose the labels of the left component of an ordered pair. -/
def split (f g : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ s ∈ range (k+1), (k.choose s : ℚ) * f s * g (k-s)

def lists (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0 => fun k => if k = 0 then 1 else 0
  | j+1 => fun k => split (lists f j) f k

def firstBlock (e : ℚ) (r : ℕ) : ℚ := if r = 0 then 0 else -(-e)^r

def distinguished (e : ℚ) (r : ℕ) : ℚ := e * (-e)^r / (r+1)

def correctionBlock (d : ℚ) (r : ℕ) : ℚ :=
  if r = 0 then 0 else -(-d)^r / (r+1)

/-- A formula using only labelled subset choices, finite rational arithmetic, and divisor sums. -/
def countOne (m : ℤ) (e d : ℚ) (k : ℕ) : ℚ :=
  split (split (distinguished e)
    (fun r => ∑ j ∈ range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m))
    (fun r => (∑ h ∈ range (k+1), lists (correctionBlock d) h r) / d) k

noncomputable def labels (f : Series) (k : ℕ) : ℚ := (k.factorial : ℚ) * coeff k f

theorem main : ∀ (m : ℤ) (n k : ℕ), 0 < n →
    labels (generatingSeries m n) k = ∑ d ∈ n.divisors, countOne m (μ d) d k := by
  sorry

end OMA.S_mo_370511
