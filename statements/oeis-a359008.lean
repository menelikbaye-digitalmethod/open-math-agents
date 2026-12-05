import Mathlib

/-!
# A359008: Jane Street's infinite sidewalk's greedy walk inverse mapping

Source: https://oeis.org/A359008, with the jump rules from
https://oeis.org/A358838 and the greedy walk https://oeis.org/A359005.

The slabs of the infinite sidewalk are numbered by the nonnegative
integers; slab `n` carries the label `L n = n / 2 + 1`. Standing on slab
`n`, one may jump forward to `n + L n`, and for `n > 0` backward to
`n - L n`. A greedy walk starts on slab `0`, moves to slab `1`, and
thereafter always prefers a backward jump, provided it lands on a slab not
visited before; otherwise it jumps forward. It is forbidden to land on an
already visited slab, so if both jumps are onto visited slabs the walk
stops ("blocked").

The walk gives the sequence of visited slabs A359005 (it is demonstrably
injective), and `a(n)`, the subject of A359008, is the step number at
which the greedy walk first reaches slab `n`. It is conjectured that
`a(n)` exists for every nonnegative integer `n`, i.e. that the greedy
walk never blocks before having reached every slab; this has been
verified by computer for all `n < 7884654`.
-/

namespace OMA.S_oeis_a359008

/-- The label of slab `n`: `L n = floor(n/2) + 1`. -/
def label (n : ℕ) : ℕ := n / 2 + 1

/-- Jumping forward from slab `n`. -/
def forward (n : ℕ) : ℕ := n + label n

/-- Jumping backward from slab `n`; truncated at `0` on `ℕ`. -/
def backward (n : ℕ) : ℕ := n - label n

/-- The greedy rule: prefer a backward jump to an unvisited slab,
otherwise jump forward. -/
def greedyNext (p : ℕ) (V : Finset ℕ) : ℕ :=
  if backward p ∈ V then forward p else backward p

/-- A state `(p, V)` is blocked when both jumps land on visited slabs. -/
def blockedAt (p : ℕ) (V : Finset ℕ) : Prop :=
  backward p ∈ V ∧ forward p ∈ V

/-- The state of the greedy walk after `k` jumps: the current slab and the
set of slabs visited before reaching it, starting from slab `0`. -/
def walkState : ℕ → ℕ × Finset ℕ :=
  fun k => Nat.iterate (fun st => (greedyNext st.1 st.2, insert st.1 st.2)) k (0, {0})

/-- Conjecture (A359008): for every slab `n` the greedy walk reaches `n`
after some number of jumps `k` without having been blocked before, i.e.
the inverse mapping `a` of the greedy walk A359005 is defined for every
nonnegative integer. -/
theorem main :
    ∀ n : ℕ, ∃ k : ℕ,
      (∀ j, j < k → ¬ blockedAt (walkState j).1 (walkState j).2) ∧ (walkState k).1 = n := by
  sorry

end OMA.S_oeis_a359008
