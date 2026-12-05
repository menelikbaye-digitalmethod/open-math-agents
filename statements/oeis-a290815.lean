import Mathlib

/-!
# OEIS A290815: m^3 dividing the numerator of the totative harmonic sum

Source: https://oeis.org/A290815
Credit: Sudharsan Rajendiran

A290815 lists the numbers `m` such that the numerator of `Sum_{k=1..m, gcd(k,m)=1} 1/k` is
divisible by `m^3`. Thomas Ordowski stated the general conjecture (Aug 2019, checked up to 10^4 by
Amiram Eldar): if, for some `e > 0`, `m^e` divides the numerator of
`Sum_{k=1..m, gcd(k,m)=1} 1/k`, then `m^(e-1)` divides the numerator of
`Sum_{k=1..m, gcd(k,m)=1} 1/k^2`. We state this conjecture.

Conventions: `m ≥ 1`; the sums are rationals in lowest terms and `Rat.num` is the (integer)
numerator; divisibility is in `ℤ`.
-/

namespace OMA.S_oeis_a290815

/-- `Sum_{k=1..m, gcd(k,m)=1} 1/k^s` as a rational number. -/
def H (s m : ℕ) : ℚ :=
  ∑ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m), 1 / (k : ℚ) ^ s

theorem main :
    ∀ m e : ℕ, 1 ≤ m → 1 ≤ e → (m : ℤ) ^ e ∣ (H 1 m).num → (m : ℤ) ^ (e - 1) ∣ (H 2 m).num := by
  sorry

end OMA.S_oeis_a290815
