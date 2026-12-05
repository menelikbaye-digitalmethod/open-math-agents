import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Adamson's alternating-transform conjecture
Source: https://oeis.org/A153197 (Gary W. Adamson, 2008)
Bessel numbers and their Jacobi fraction: https://oeis.org/A006789
Credit: @NOELOO6

The Bessel series is the Jacobi continued fraction with diagonal entries
1,2,3,… and unit square numerators (Flajolet and Schott, 1990). At depth
d the final tail is zero. The coefficient of degree n is read at depth
n+1. The binomial transform has ordinary generating series
(1-X)⁻¹ f(X/(1-X)). With the two prepended ones specified by Adamson,
INVERT has series (1-X-X² f)⁻¹. The theorem includes the usual binomial
coefficient formula and covers either starting operation and either parity.
The initial series is arbitrary, which includes the stated all-ones
Hankel-transform case.
-/

namespace OMA.S_oeis_a153197
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

abbrev S := ℚ⟦X⟧

def geom : S := (1-X)⁻¹
def binom (f : S) : S := geom * subst (X*geom) f
def strip (b : ℕ) (f : S) : S := (1-(b:S)*X-X^2*f)⁻¹

def truncation (b : ℕ) : ℕ → S
  | 0 => 0
  | d+1 => strip b (truncation (b+1) d)

def jacobi (b : ℕ) : S := mk fun n => coeff n (truncation b (n+1))

def firstBinom (f : S) := strip 1 (binom f)
def firstInvert (f : S) := binom (strip 1 f)
 
theorem main :
    (∀ (f : S) (n : ℕ), coeff n (binom f)=∑ j ∈ range (n+1),(n.choose j:ℚ)*coeff j f) ∧
    (binom (jacobi 1)=jacobi 2 ∧ strip 1 (jacobi 2)=jacobi 1) ∧
    (∀ (f : S) (r n : ℕ), n < 2*r →
    coeff n (firstBinom^[r] f)=coeff n (jacobi 1) ∧
    coeff n (binom (firstBinom^[r] f))=coeff n (jacobi 2) ∧
    coeff n (firstInvert^[r] f)=coeff n (jacobi 2) ∧
    coeff n (strip 1 (firstInvert^[r] f))=coeff n (jacobi 1)) := by
  sorry

end
end OMA.S_oeis_a153197
