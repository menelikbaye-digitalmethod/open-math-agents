import Mathlib

/-!
# A344083: a(n) = f(x)+f(y)+f(z), where (x,y,h) is the n-th Pythagorean triple listed in (A046083, A046084, A009000), and f(m)=A176775(m) is the index of m as k-gonal number for the smallest possible k.

Source: https://oeis.org/A344083
Credit: @sobrien032

Michel Marcus (2021) gives the minimum 6 and identifies the witness as (3, 4, 5).
The conjecture is:
"Conjecture: there are no other Pythagorean triples that give this minimum. In other words, it is the only triple with 3 A090467 terms."

The name's h and z both denote the hypotenuse. A344083 has offset 1,1 and starts
at the triple (3, 4, 5). A046083 and A046084 are the shorter and longer legs,
and A009000 is the hypotenuse. The entry's PARI program sorts triples by
hypotenuse, then longer leg, then shorter leg. The conjecture concerns the
members of this list, so it is stated directly over all positive triples with
the shorter leg first, including nonprimitive triples. The score of each
triple is its A344083 value wherever it occurs in the list.

The i-th k-gonal number is i + (k − 2) times the binomial coefficient (i, 2),
with k ≥ 3 and i ≥ 1. For m ≥ 3, A176774(m) is the least such k representing m,
and A176775(m) is the index in that order. Both sequences begin at m = 3.
There is always a representation in this range since the second m-gonal
number is m. The Lean definitions use 0 when the relevant search has no
witness. Every side of a positive Pythagorean triple is at least 3.

A090467 has offset 1,2 and consists of positive integers with no k-gonal
representation with k ≥ 3 and i ≥ 3. Its formula identifies membership for
m ≥ 3 with A176775(m) = 2. Both phrasings of the uniqueness claim are stated
using their respective definitions.
-/

namespace OMA.S_oeis_a344083

/-- The polygonal number of order `k` and index `i`. -/
def polygonal (k i : ℕ) : ℕ :=
  i + (k - 2) * i.choose 2

open Classical in
/-- A176774 on its domain `m ≥ 3`. -/
noncomputable def leastOrder (m : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 3 ≤ k ∧ ∃ i : ℕ, 1 ≤ i ∧ polygonal k i = m then
    Nat.find h
  else 0

open Classical in
/-- A176775 on its domain `m ≥ 3`. -/
noncomputable def f (m : ℕ) : ℕ :=
  if h : ∃ i : ℕ, 3 ≤ leastOrder m ∧ 1 ≤ i ∧ polygonal (leastOrder m) i = m then
    Nat.find h
  else 0

/-- A344083 evaluated at the triple rather than its sequence position. -/
noncomputable def score (x y z : ℕ) : ℕ :=
  f x + f y + f z

/-- Membership in A090467. -/
def inA090467 (m : ℕ) : Prop :=
  0 < m ∧ ¬ ∃ k i : ℕ, 3 ≤ k ∧ 3 ≤ i ∧ polygonal k i = m

/-- The positive triples listed in A046083, A046084 and A009000. -/
def listedTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ 0 < z ∧ PythagoreanTriple x y z

/-- The triple (3, 4, 5) uniquely attains score 6 and uniquely has three A090467 sides. -/
theorem main : ∀ x y z : ℕ,
    (listedTriple x y z ∧ score x y z = 6 ↔ x = 3 ∧ y = 4 ∧ z = 5) ∧
    (listedTriple x y z ∧ inA090467 x ∧ inA090467 y ∧ inA090467 z ↔
      x = 3 ∧ y = 4 ∧ z = 5) := by
  sorry

end OMA.S_oeis_a344083
