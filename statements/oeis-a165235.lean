import Mathlib

/-!
# A165235: Least prime p such that the n+1 numbers p + 2^k - 2, k=1..n+1, are all prime.

Source: https://oeis.org/A165235
Credit: @sobrien032

OEIS revision 16 (August 27, 2026), T. D. Noe. The board quotes the first comment:

"The n+1 primes have common differences of 2^k for k=1..n. For any n, the set
{2^k - 2, k=1..n+1} is admissible. Hence by the prime k-tuple conjecture, an infinite
number of primes p should exist for each n. Note that a(1) is the first term of
the twin primes A001359 and a(2) is the first term of prime triples A022004.
The a(12) term is greater than 10^12."

The offset is 1,1. Sequence indices start at 1, and the first term with absolute
value greater than 1 is the first displayed term. For each index n ≥ 1, a(n) is
the least prime start p of the indicated tuple. The zero shift at k = 1 forces
p itself to be prime. All exponents used in the tuple are positive, so 2^k - 2
is nonnegative and its natural subtraction agrees with integer subtraction.
The definition takes the natural infimum, which agrees with the least element
when one exists and has Lean's default value 0 on an empty set. The OEIS entry
does not prescribe a value if there is no start.

The common differences are the successive gaps in order of increasing k. A
finite list of integer shifts is admissible when every prime modulus has a
residue class avoiding zero for every shifted value. The prime k-tuple
hypothesis is the infinitude assertion for admissible lists of translates
x + b of a positive integer x. Primality of an integer translate is expressed
using its natural value: a nonpositive translate has natural value 0 and fails
the primality condition. Infinitude for A165235 is conditional on this
hypothesis. The gap, admissibility, first-term and finite lower-bound claims
are unconditional.

The first terms of the referenced sequences are their least starting primes:
the pattern (p, p + 2) for A001359 and (p, p + 2, p + 6) for A022004.
The separate second comment and formula about A110096 are outside the quoted
board paragraph.
-/

namespace OMA.S_oeis_a165235

/-- The shift at exponent k. It is used only at positive exponents in a tuple. -/
def shift (k : ℕ) : ℕ := 2 ^ k - 2

/-- The k-th translated value, with exponents counted from 1. -/
def value (p k : ℕ) : ℕ := p + shift k

/-- All n+1 translated values, including p at exponent 1, are prime. -/
def IsStart (n p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → (value p k).Prime

/-- A165235(n), at indices n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | IsStart n p}

/-- The shifts at exponents 1 through n+1, in order. -/
def shifts (n : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin (n + 1) => (shift (i.val + 1) : ℤ))

/-- A residue class remains available at every prime modulus. -/
def Admissible (bs : List ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ZMod q, ∀ b ∈ bs, r + (b : ZMod q) ≠ 0

/-- The infinitude form of the monic prime k-tuple conjecture. -/
def PrimeKTuple : Prop :=
  ∀ bs : List ℤ, Admissible bs →
    {x : ℕ | 0 < x ∧ ∀ b ∈ bs, ((x : ℤ) + b).toNat.Prime}.Infinite

/-- The first term of OEIS A001359. -/
noncomputable def firstTwin : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (p + 2).Prime}

/-- The first term of OEIS A022004. -/
noncomputable def firstTriple : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, IsStart n p →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → value p (k + 1) - value p k = 2 ^ k) ∧
    (∀ n : ℕ, 1 ≤ n → Admissible (shifts n)) ∧
    (PrimeKTuple → ∀ n : ℕ, 1 ≤ n → {p : ℕ | IsStart n p}.Infinite) ∧
    a 1 = firstTwin ∧ a 2 = firstTriple ∧ a 12 > 10 ^ 12 := by
  sorry

end OMA.S_oeis_a165235
