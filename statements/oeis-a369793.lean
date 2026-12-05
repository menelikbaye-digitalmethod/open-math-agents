import Mathlib

/-!
# A369793: a(n) is the number of occurrences of n in A063655.

Source: https://oeis.org/A369793
Credit: @sobrien032

"Construct a directed graph whose vertex set is the set of all positive integers, and a directed
edge from k to n belongs to this graph iff A063655(k) = n. a(n) is the in-degree of the vertex n
in this graph. As conjectured in A369110, it is also conjectured here that the only cycles in this
graph are from 4 to itself and between 5 and 6."

A063655 has offset 1. Its value at area `k` is the least semiperimeter `d + k / d` over the
positive divisors `d` of `k`. The division is exact because `d` divides `k`. The value at
zero is set to zero to give a total function on naturals. The graph uses positive naturals
as both endpoints.

A369793 has offset `1,4`. Its first index is 1, and its first term greater than 1 is the fourth
term. As in the entry's Python formula, `a n` counts the positive indices `k` up to
`floor(n^2 / 4)` with semiperimeter `n`. This bound follows from `4*u*v ≤ (u+v)^2`
for the sides of a minimizing rectangle. The in-degree counts all incoming edges on the
positive integers, using extended cardinality so an infinite set would have value infinity.

In this graph each positive vertex has one successor. A directed edge lies on a cycle if
iteration from its target returns to its source. Zero return steps are allowed for a loop,
and the first return gives a cycle with distinct vertices. Thus the three specified cycle
edges describe exactly the loop at 4 and the two-cycle 5 → 6 → 5.
-/

namespace OMA.S_oeis_a369793

/-- A063655(k), the smallest semiperimeter of a positive integral rectangle of area `k`. -/
def semiperimeter (k : ℕ) : ℕ :=
  if hk : k = 0 then 0 else
    (k.divisors.image fun d => d + k / d).min'
      ⟨k + k / k, Finset.mem_image.mpr ⟨k, Nat.mem_divisors_self k hk, rfl⟩⟩

/-- An edge of the graph on positive integers used in A369793. -/
def Edge (k n : ℕ) : Prop :=
  0 < k ∧ 0 < n ∧ semiperimeter k = n

/-- The number of indices at which A063655 takes value `n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n ^ 2 / 4)).filter fun k => semiperimeter k = n).card

/-- An edge followed by a return path in the functional graph. -/
def CycleEdge (k n : ℕ) : Prop :=
  Edge k n ∧ ∃ t : ℕ, (semiperimeter^[t]) n = k

theorem main :
    (∀ k n : ℕ, 0 < k → 0 < n → (Edge k n ↔ semiperimeter k = n)) ∧
    (∀ n : ℕ, 0 < n → (a n : ℕ∞) = {k : ℕ | Edge k n}.encard) ∧
    (∀ k n : ℕ, CycleEdge k n ↔
      (k = 4 ∧ n = 4) ∨ (k = 5 ∧ n = 6) ∨ (k = 6 ∧ n = 5)) := by
  sorry

end OMA.S_oeis_a369793
