import Mathlib

/-!
# A147639: Numbers C which generate successive records of the merit function of the ABC conjecture admitting only C which are powers of 2.

Source: https://oeis.org/A147639
Credit: @sobrien032

"In a variant of the ABC conjecture (see A120498) we look at triples (A,B,C) restricted to
A+B=C, gcd(A,B)=1, and at the merit function L(A,B,C)=log(C)/log(rad(A*B*C)), where rad()
is the squarefree kernel A007947, as usual. Watching for records in L() as C runs through the
integers generates A147302. In this sequence here, we admit only the C of the sequence A000079,
which avoids some early larger records that would be created by unrestricted C, and leads to a
slower increase of the L-values. · If the ABC conjecture is true this sequence is finite."

The entry (Artur Jasinski, 2008; revision 16) considers positive integers. Its example
specifies `0 < A < B < C` and takes the largest merit at each `C`. Positivity and
`A + B = C` imply `B < C`. A000079 consists of `2^k` for natural `k`, including
`k = 0`. The powers 1 and 2 have no admissible triple. A007947 is the product of distinct
prime divisors and is represented by Mathlib's radical. The choice of natural logarithms
leaves the merit ratio unchanged.

A value `C` appears once if its maximum exceeds the merit of every admissible triple
at a smaller power of two. Thus ties at an earlier `C` are excluded. This follows the
example's convention of keeping only the best merit at each `C`. A147302 provides the
unrestricted comparison described in the entry and begins at `C = 2`. The offset `1,1`
for A147639 means that the sequence
starts at index 1 and its first term of magnitude greater than one is also at index 1:
`a(1) = 4`. The sequence lists the record values in increasing order, so its finiteness
is finiteness of that set of values.

The abc hypothesis is the standard finite-exceptions form for all positive coprime
sum triples and every real `ε > 0`.
-/

namespace OMA.S_oeis_a147639

open UniqueFactorizationMonoid

/-- A positive coprime sum triple. The sum condition also implies pairwise coprimality. -/
def abcTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b

/-- The ordinary abc conjecture in its finite-exceptions form. -/
def abcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {t : ℕ × ℕ × ℕ | abcTriple t.1 t.2.1 t.2.2 ∧
      ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}.Finite

/-- A triple considered in the search restricted to powers of two. -/
def admissible (a b c : ℕ) : Prop :=
  abcTriple a b c ∧ a < b ∧ ∃ k : ℕ, c = 2 ^ k

/-- The merit of an admissible triple, using the squarefree kernel of its product. -/
noncomputable def merit (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log ((radical (a * b * c) : ℕ) : ℝ)

/-- The values at which the largest merit strictly improves on all earlier eligible triples. -/
def recordValues : Set ℕ :=
  {c | ∃ a b, admissible a b c ∧
    (∀ a' b', admissible a' b' c → merit a' b' c ≤ merit a b c) ∧
    (∀ a' b' c', c' < c → admissible a' b' c' → merit a' b' c' < merit a b c)}

/-- If the abc conjecture is true, A147639 is finite. -/
theorem main : abcConjecture → recordValues.Finite := by
  sorry

end OMA.S_oeis_a147639
