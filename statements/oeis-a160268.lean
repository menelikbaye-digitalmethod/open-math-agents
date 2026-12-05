import Mathlib

/-!
# A160268: Odd numbers k for which A006694( (k-1)/2 ) < A006694( (A000265(3k+1)-1)/2 ).

Source: https://oeis.org/A160268
Credit: @kristianstoyl

The conjecture listed in the entry (comment by the author of the sequence, Vladimir Shevelev):
* Conjecture: For every k in the sequence, the number k^2 is in the sequence as well.

The statement below is the conjecture as written. It is expected to be settled by a disproof:
k = 149 is a term (A006694(74) = 1 < 2 = A006694(3), since 3*149 + 1 = 448 = 2^6 * 7), but
149^2 = 22201 is not (A006694(11100) = 2 is not less than A006694(8325) = 1, since
3*22201 + 1 = 66604 = 2^2 * 16651 and 2 is a primitive root of the prime 16651).

Conventions (interpretation choices):
- A006694(m) is the number of cyclotomic cosets of 2 modulo 2m + 1, not counting the coset {0}
  (the convention of A006694: A006694(0) = 0, A006694(1) = 1). Cosets are the orbits of
  x -> 2x on the residues modulo 2m + 1; `A006694 m` is the number of orbits on the nonzero
  residues.
- A000265(n) is the odd part of n, `n / 2 ^ (n.factorization 2)`.
- `InSeq k` says that k is a term: k is odd and the inequality of the name holds; (k-1)/2 and
  (A000265(3k+1)-1)/2 are exact divisions since k and A000265(3k+1) are odd.
- The conjecture is stated for all k (for all terms of the sequence, with no offset involved).

Data check: `Nat.card` of a quotient cannot be evaluated, so the check uses a computable twin of
`A006694` (it counts the nonzero residues x modulo 2m + 1 that are the least element of their
orbit under doubling). Evaluated in Lean with this twin, the odd k <= 379 that satisfy the
inequality of the name are exactly the 56 DATA terms of A160268 (11, 23, 37, ..., 373, 379), and
the twin reproduces the first 30 DATA terms of A006694. For the counterexample the twin gives
A006694(74) = 1 and A006694(3) = 2; the values A006694(11100) = 2 and A006694(8325) = 1 were
computed outside Lean with the formula Sum_{d | N, d > 1} phi(d)/ord_d(2) for the number of
cosets modulo N (a disproof only needs A006694(11100) >= 1 and A006694(8325) <= 1).
-/

namespace OMA.S_oeis_a160268

/-- `x` and `y` lie in the same cyclotomic coset of 2 modulo `N`. -/
def SameCoset (N : ℕ) (x y : ZMod N) : Prop := ∃ k : ℕ, y = 2 ^ k * x

/-- OEIS A006694: the number of cyclotomic cosets of 2 on the nonzero residues modulo `2m + 1`. -/
noncomputable def A006694 (m : ℕ) : ℕ :=
  Nat.card (Quot (fun x y : {x : ZMod (2 * m + 1) // x ≠ 0} => SameCoset (2 * m + 1) x.1 y.1))

/-- OEIS A000265: the odd part of `n`. -/
def A000265 (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

/-- `k` is a term of A160268. -/
def InSeq (k : ℕ) : Prop :=
  Odd k ∧ A006694 ((k - 1) / 2) < A006694 ((A000265 (3 * k + 1) - 1) / 2)

/-- Shevelev's conjecture: if `k` is in the sequence, then so is `k^2`. -/
theorem main : ∀ k : ℕ, InSeq k → InSeq (k ^ 2) := by
  sorry

end OMA.S_oeis_a160268
