import Mathlib

/-!
# OEIS A387387: least consecutive-prime translate of an admissible composition

Sources: https://oeis.org/A387387, https://oeis.org/A387383, https://oeis.org/A066099
Credit: @alecdibble

A387387 has offset 1. A387383(n) is the n-th natural-number code whose
composition in the standard graded reverse lexicographic order is admissible.
The empty composition has code 0. A066099 decodes a code by taking the
one-based positions of its set bits from right to left, adjoining 0, taking
successive differences, and reversing their order. Thus its cumulative shifts
are the diameter minus each of those positions, along with both endpoints.

A387387(n) is the least starting prime whose primes on the closed interval
through the final shift are exactly those prescribed by the composition. It is
0 when no such prime exists. As the source allows the prime k-tuple conjecture,
we use its qualitative form, the premise in pinned Formal Conjectures #884
and Conjecture 1.1 of
https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf.
-/

namespace OMA.S_oeis_a387387

/-- Positive translates must be possible locally at every prime. -/
def Admissible (shifts : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ℕ, r < q ∧ ∀ s ∈ shifts, s % q ≠ r

/-- The qualitative Hardy–Littlewood prime tuples hypothesis on integer shifts. -/
def QualitativePrimeTuples : Prop :=
  ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
    {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite

/-- The cumulative offsets, including zero and the diameter, of the composition with code k. -/
def shifts (k : ℕ) : Finset ℕ :=
  insert 0 (insert k.size
    (k.bitIndices.toFinset.image (fun j => k.size - (j+1))))

/-- A387383(n), with indices beginning at 1. -/
noncomputable def compositionCode (n : ℕ) : ℕ :=
  Nat.nth (fun k => Admissible (shifts k)) (n-1)

/-- Exactly the specified shifted primes occur between the starting and ending primes. -/
def ConsecutiveTranslate (k p : ℕ) : Prop :=
  p.Prime ∧ ∀ d : ℕ, d ≤ k.size → ((p+d).Prime ↔ d ∈ shifts k)

/-- A387387(n) is the least qualifying prime or zero in the absence of one. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, ConsecutiveTranslate (compositionCode n) p then Nat.find h else 0

theorem main : QualitativePrimeTuples → ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a387387
