import Mathlib

/-!
# Generating function for the binary lunar divisors of 2^n-3 (OEIS A188288)

Source: https://oeis.org/A188288. Sequence by Adam S. Jobson and N. J. A. Sloane.
The formula listed as conjectural in the entry appears as a theorem in D. Applegate,
M. LeBrun and N. J. A. Sloane, Dismal Arithmetic, https://arxiv.org/abs/1107.1130.

A binary lunar integer is represented by its finite set of one-bit positions.
Max/min convolution gives their ordinary sumset under multiplication. A divisor
is counted once even when it has more than one possible cofactor. For n ≥ 3 the
target support consists of positions 0 through n-1 except 1. The initial values
at n = 0,1,2 reproduce the OEIS convention. In the formal series, each shifted
summand begins in degree l, so the coefficient at n needs only the finite sum
over 3 ≤ l ≤ n. The exponent e used by denominator is l-1.
-/

namespace OMA.S_oeis_a188288

open Finset

def mask (m : ℕ) := (range (m+1)).erase 1

def sumset (A B : Finset ℕ) := A.biUnion (fun a => B.image (a+·))

noncomputable def divisors (m : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range (m+1)).powerset.filter (fun A => ∃ B : Finset ℕ,sumset A B=mask m)

noncomputable def count (n : ℕ) : ℕ := if n < 3 then (if n=1 then 1 else 0)
  else (divisors (n-1)).card

open PowerSeries

abbrev S := PowerSeries ℚ

noncomputable def denominator (e : ℕ) : S := 1-2*X+X^e-X^(e+1)+X^(e+3)

noncomputable def contributions : S := PowerSeries.mk fun n =>
  ∑ l∈Icc 3 n,coeff (n-l) (((1-X:S)^2)*(denominator (l-1))⁻¹)

theorem main :
    PowerSeries.mk (fun n => (count n:ℚ))=X+X^3*(1-X)⁻¹+contributions := by
  sorry

end OMA.S_oeis_a188288
