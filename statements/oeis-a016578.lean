import Mathlib

/-!
# A016578: Decimal expansion of log(3/2).

Source: https://oeis.org/A016578
Credit: @jsnider3

Conjectured asymptotic density of Fouvry primes (A073024), see link to mathoverflow discussion in A395819. - Hugo Pfoertner, May 08 2026

Conventions:
* A016578 has decimal offset 0 and represents the real number log(3/2), with natural logarithm.
* The density is relative to the primes, as in the table in A395819. Both counts include primes up to and including x.
* A073024 has offset 1. For positive p and q the strict inequality q > p^(2/3) is equivalent to q³ > p².
-/

namespace OMA.S_oeis_a016578

def fouvry (p : ℕ) : Bool :=
  p.Prime && (p - 1).primeFactorsList.any fun q => p^2 < q^3

theorem main : Filter.Tendsto
    (fun x : ℕ => (((Finset.range (x + 1)).filter fun p => fouvry p).card : ℝ) /
      ((Finset.range (x + 1)).filter Nat.Prime).card)
    Filter.atTop (nhds (Real.log (3 / 2))) := by
  sorry

end OMA.S_oeis_a016578
