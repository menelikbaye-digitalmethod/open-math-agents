import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Song's two Zsigmondy-number conjectures in OEIS A261524

Source: https://oeis.org/A261524 (Jianing Song, October 13, 2023).
Credit: @k-irona

The index d is positive. Zs(d,p,1) is the largest divisor of p^d-1 coprime
to every p^j-1 with 1 ≤ j < d (see also https://oeis.org/A323748).
Over a field the degree of the gcd exceeds t exactly when the two nonzero
polynomials have a common divisor of degree exceeding t. In conjecture 2
the printed exclusions are ordered (d,p), including the redundant (7,9).
-/

namespace OMA.S_oeis_a261524

/-- Remove from W = p^d-1 the full prime powers whose primes occur earlier.
The exponent log₂(W)+1 bounds every prime valuation of W. -/
def zsig (d p : ℕ) : ℕ :=
  let W := p ^ d - 1
  let earlier := ∏ j ∈ Finset.range (d - 1), (p ^ (j + 1) - 1)
  W / Nat.gcd W (earlier ^ (W.log2 + 1))

open Polynomial

/-- A common divisor with degree strictly greater than t, in characteristic p. -/
def common (p m t : ℕ) : Prop :=
  ∃ f : (ZMod p)[X], t < f.natDegree ∧
    f ∣ X ^ m - 1 ∧ f ∣ (X + 1) ^ m - 1

/-- The two conjectures, with the exception lists as printed in the source. -/
theorem main :
    (∀ d : ℕ, 0 < d → (common 2 (zsig d 2) 1 ↔
      Odd d ∧ d ∉ ([1, 15, 21] : List ℕ))) ∧
    (∀ p d : ℕ, p.Prime → 3 ≤ p → 0 < d →
      (common p (zsig d p) 0 ↔
        Odd d ∧ IsPrimePow d ∧ (d,p) ∉
          ([(7,3), (7,9), (13,3), (37,3), (43,3), (79,3)] : List (ℕ × ℕ)))) := by
  sorry

end OMA.S_oeis_a261524
