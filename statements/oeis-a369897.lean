import Mathlib

/-!
# A369897: Numbers k such that k and k + 1 each have 10 prime divisors, counted with multiplicity.

Source: https://oeis.org/A369897
Credit: @sobrien032

The conjecture in the comments of revision 8:
"If a and b are coprime terms of A046312, one of them even, then Dickson's conjecture implies there are infinitely many terms k where k/a and (k+1)/b are primes."

A046312 lists the positive integers with exactly nine prime factors, counted with
multiplicity. A046314 uses the same definition with ten factors. A369897 lists the
positive integers k for which k and k + 1 are both in A046314. In Lean,
`Nat.IsAlmostPrime r n` requires n to be nonzero and counts factors with multiplicity.

All three entries have offset 1,1: the first term is indexed by 1 and the first
term already has absolute value greater than 1. The conjecture quantifies over
the values in the sequences. The variables a and b form an ordered pair, and
either may be the even term. Prime quotients are exact, expressed by
k = a * p and k + 1 = b * q for natural primes p and q.

Dickson's conjecture is stated for an arbitrary nonempty finite family of
integer affine linear forms with positive leading coefficients. Admissibility
means that for each prime there is an integer input at which it divides none
of the form values. The simultaneous positive prime values must occur at
infinitely many positive integer inputs. The `Int.toNat` in the primality test
sends nonpositive values to zero, which fails that test.

The other prose comment gives the equivalent A046314 membership definition.
There is no separate conjecture in this revision.
-/

namespace OMA.S_oeis_a369897

/-- Membership in the range of A046312. -/
def inA046312 (n : ℕ) : Prop := Nat.IsAlmostPrime 9 n

/-- Membership in the range of A046314. -/
def inA046314 (n : ℕ) : Prop := Nat.IsAlmostPrime 10 n

/-- Membership in the range of A369897. -/
def inA369897 (k : ℕ) : Prop := inA046314 k ∧ inA046314 (k + 1)

/-- Dickson's conjecture for finite families of admissible linear forms. -/
def Dickson : Prop :=
  ∀ (r : ℕ), 0 < r →
    ∀ (A : Fin r → ℕ) (B : Fin r → ℤ),
      (∀ i, 0 < A i) →
      (∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ (A i : ℤ) * t + B i) →
      {n : ℕ | 0 < n ∧ ∀ i, ((A i : ℤ) * (n : ℤ) + B i).toNat.Prime}.Infinite

theorem main :
    ∀ a b : ℕ, inA046312 a → inA046312 b → a.Coprime b → (Even a ∨ Even b) →
      Dickson →
      {k : ℕ | inA369897 k ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = a * p ∧ k + 1 = b * q}.Infinite := by
  sorry

end OMA.S_oeis_a369897
