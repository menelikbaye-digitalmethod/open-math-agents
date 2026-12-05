import Mathlib

/-!
# OEIS A066674: Least number m such that phi(m) is divisible by the n-th prime

Source: https://oeis.org/A066674
Credit: Sudharsan Rajendiran

A066674(n) is the least m such that the n-th prime p divides phi(m). The entry asks whether this
sequence coincides with A035095 (the smallest prime congruent to 1 modulo prime(n)); it does for
the first 5*10^6 terms (Donovan Johnson), and the summary by N. J. A. Sloane, B. Poonen and E. Bach
(Jan 2013) says the two are probably the same, but this is an open question (by Poonen's remark it
is equivalent to the least prime q = 1 (mod p) being below p^2). We state the conjectured
equality A066674(n) = A035095(n) for all n.

Conventions: we index by the prime p = prime(n) itself instead of by n. The least m is taken over
positive m (phi(0) = 0 in Mathlib), as an `sInf` of a nonempty set (p^2 is in it). The least prime
q with q = 1 (mod p) is `sInf {q | q.Prime ∧ q % p = 1}` (nonempty by Dirichlet). Both definitions
reproduce the 20 listed terms (checked numerically).
-/

namespace OMA.S_oeis_a066674

/-- A066674 at the prime p: the least positive m with p dividing phi(m). -/
noncomputable def a (p : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ p ∣ Nat.totient m}

/-- A035095 at the prime p: the smallest prime congruent to 1 modulo p. -/
noncomputable def b (p : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ q % p = 1}

theorem main : ∀ p : ℕ, p.Prime → a p = b p := by
  sorry

end OMA.S_oeis_a066674
