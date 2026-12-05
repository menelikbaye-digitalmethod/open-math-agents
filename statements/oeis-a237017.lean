import Mathlib

/-!
# A237017: Primes which start a Cunningham chain of length 4 where every entity of the chain is smallest of the prime number pair (p, p+8).

Source: https://oeis.org/A237017
Credit: @sobrien032

The conjecture: "This sequence is infinite under Dickson's conjecture."

Definition (Abhiram R Devesh, 2014; OEIS revision 27): for a start `p`, the chain has
first term `p` and each subsequent term is twice its predecessor plus one.
The four positions 1 through 4 in the entry are indexed in Lean by `Fin 4`, starting
at 0. At each of these positions both the term and the term plus 8 must be prime.
The pair condition allows other primes between the two members. The example and
program use first-kind chains, and the program permits extensions of the four terms.

The offset is `1,1`: the starts are listed in increasing order from `a(1) = 359`,
which is also the first term exceeding 1. Infinitude of the set of qualifying starts
expresses infinitude of this increasing enumeration.

Dickson's conjecture ranges over arbitrary finite families of affine forms
`a i * n + b i` with integer coefficients and positive leading coefficients.
For each prime modulus there must be a natural input at which none of the forms
is divisible by that prime. Natural inputs represent every residue class. The
conjecture asserts infinitely many natural inputs at which all the values are
positive primes. Here integer `toNat` maps negative values to zero, which fails
the primality test. For the empty family every natural input qualifies.
-/

namespace OMA.S_oeis_a237017

/-- The zero-indexed terms of the first-kind Cunningham recurrence starting at `p`. -/
def chainTerm (p : ℕ) : ℕ → ℕ
  | 0 => p
  | i + 1 => 2 * chainTerm p i + 1

/-- A237017 contains the starts for which all four indicated prime pairs exist. -/
def IsStart (p : ℕ) : Prop :=
  ∀ i : Fin 4, (chainTerm p i).Prime ∧ (chainTerm p i + 8).Prime

/-- Dickson's conjecture for finite families of integer affine forms. -/
def DicksonConjecture : Prop :=
  ∀ (ι : Type) [Fintype ι] (a b : ι → ℤ),
    (∀ i, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ i, ¬ (q : ℤ) ∣ a i * (n : ℤ) + b i) →
    Set.Infinite {n : ℕ | ∀ i, (a i * (n : ℤ) + b i).toNat.Prime}

theorem main : DicksonConjecture → Set.Infinite {p : ℕ | IsStart p} := by
  sorry

end OMA.S_oeis_a237017
