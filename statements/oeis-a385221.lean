import Mathlib

/-!
# A385221: Primes p such that multiplicative order of 4 modulo p is odd.

Source: https://oeis.org/A385221
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A385221 (Jianing Song, Jun 22 2025): Conjecture: this
sequence has density 7/12 among the primes (see A014663).

Conventions:
* The sequence has offset 1 (data 3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 73, ...).
* The multiplicative order of 4 modulo p is `orderOf` of the residue class of 4 in `ZMod p`; when
  p divides 4 this class is 0, `orderOf` is 0 and p is not a term.
* `This sequence has density c among the primes` says that the number of terms not exceeding N
  divided by the number pi(N) of primes not exceeding N tends to c as N tends to infinity
  (`Filter.Tendsto`); the number of terms up to N is `Set.ncard` of a finite set and pi(N) is
  `Nat.primeCounting N`.
-/

namespace OMA.S_oeis_a385221

/-- p is a term of A385221. -/
def T (p : ℕ) : Prop := p.Prime ∧ Odd (orderOf (((4 : ℤ) : ZMod p)))

/-- The conjecture recorded in A385221. -/
theorem main : Filter.Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p ≤ N ∧ T p} : ℝ) /
    (Nat.primeCounting N : ℝ)) Filter.atTop (nhds (7 / 12)) := by
  sorry

end OMA.S_oeis_a385221
