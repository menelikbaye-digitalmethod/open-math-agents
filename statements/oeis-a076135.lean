import Mathlib

/-!
# A076135: Odd and even prime-factor counts
Source: https://oeis.org/A076135
The stated minimality claim ranges over all positive integers. Omega counts
prime factors with multiplicity, and O and E count odd and even Omega values.
-/

namespace OMA.S_oeis_a076135

def O (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => k.primeFactorsList.length % 2 = 1)).card

def E (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => k.primeFactorsList.length % 2 = 0)).card

theorem main : IsLeast {n : ℕ | 0 < n ∧ O n + 1 = E n} 906180359 := by
  sorry

end OMA.S_oeis_a076135
