import Mathlib

/-!
# A147306: Numbers C in successive records of the merit function of the ABC conjecture considering only C from A033845.

Source: https://oeis.org/A147306
Credit: @sobrien032

Artur Jasinski's entry, with the Maple program added by R. J. Mathar, describes the problem:

"In a variant of the ABC conjecture (see A120498) we look at triples (A,B,C) restricted to
A+B=C, gcd(A,B)=1, and at the merit function L(A,B,C)=log(C)/log(rad(A*B*C)), where rad()
is the squarefree kernel A007947, as usual. Watching for records in L() as C runs through
the integers generates A147302. In this sequence here, we admit only the C of the sequence
A033845, which avoids some early larger records that would be created by unrestricted C,
and leads to a slower increase of the L-values. · If the ABC conjecture is true this
sequence is finite."

The radical is the product of the distinct prime divisors, with the empty product at 1 equal
to 1. The logarithms are real natural logarithms. On the eligible triples the radical is
at least 2, so the quotient has positive denominator.

The input set A033845 consists of C = 2^i * 3^j with i,j ≥ 1, as required by the Maple
test for divisibility by both 2 and 3 and the absence of any other prime factor. For each
such C we use positive integers A < B with A + B = C and gcd(A,B) = 1.
The order A < B fixes the symmetry of A and B. The potential equality A = B in the Maple
loop would force A = B = 1 by coprimality, whereas every eligible C is at least 6.

We read the sequence as the increasing list of distinct C whose best merit strictly exceeds
every merit at a smaller eligible C, following the listed terms and the per-C record convention
of A147302. Equivalently, some admissible triple at C beats every admissible triple at smaller
C. The Maple loop can print the same C more than once when its running record improves within
the inner loop, as at C = 54. Each C contributes one term to the published sequence.
The offset is 1,1. The first term is 6 at index 1, so the first position with magnitude
greater than 1 is also 1. Finiteness of the sequence is finiteness of its set of terms,
so this formulation needs no indexing beyond the last record.
The comparison to the unrestricted sequence describes the construction. The entry's conjecture
is the conditional finiteness assertion.

The ABC conjecture is taken in its standard finite-exceptions form. For every real ε > 0,
there are finitely many positive coprime triples A + B = C with rad(A*B*C)^(1+ε) < C.
For triples with A + B = C, coprimality of A and B is equivalent to pairwise coprimality.
The ABC hypothesis quantifies over unrestricted positive triples.
-/

namespace OMA.S_oeis_a147306

/-- The product of the distinct prime factors of a positive natural number. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The merit of a positive coprime triple. -/
noncomputable def merit (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log (radical (a * b * c) : ℝ)

/-- The values of C admitted by A033845. -/
def Eligible (c : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ c = 2 ^ i * 3 ^ j

/-- Positive coprime summands and their sum. -/
def IsABCTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b

/-- An eligible C and the ordered representative A < B. -/
def Admissible (a b c : ℕ) : Prop :=
  IsABCTriple a b c ∧ a < b ∧ Eligible c

/-- The terms of A147306, to be listed in increasing order from index 1. -/
def recordCs : Set ℕ :=
  {c | ∃ a b, Admissible a b c ∧
    ∀ a' b' c' : ℕ, c' < c → Admissible a' b' c' → merit a' b' c' < merit a b c}

/-- The ABC conjecture in its finite-exceptions form. -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧
      (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}.Finite

/-- If the ABC conjecture holds, A147306 is finite. -/
theorem main : ABCConjecture → recordCs.Finite := by
  sorry

end OMA.S_oeis_a147306
