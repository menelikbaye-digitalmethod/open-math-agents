import Mathlib.Data.BitVec

/-!
# OEIS A295089

Sources https://oeis.org/A295089 and https://oeis.org/A131649.

A131649 starts at index 3 and lists the cycle lengths 3, 5, 7, and so on.
Its index `k` therefore refers to the cycle of length `2 * k - 3`.
On an odd cycle every assignment of two available colors to the edges is
improper, since the edge colors cannot alternate all the way around.
Distinct colorings are counted up to rotations and reflections of the cycle.
-/

namespace OMA.S_oeis_a295089

/-- Count each orbit by its least binary encoding. Rotating a bit string gives
a rotation of the cycle and rotating its reversal gives a reflection. -/
def a131649 (k : ℕ) : ℕ :=
  let edgeCount := 2 * k - 3
  (List.range (2 ^ edgeCount)).countP fun code =>
    let coloring := BitVec.ofNat edgeCount code
    (List.range edgeCount).all fun shift =>
      decide (code ≤ (coloring.rotateLeft shift).toNat) &&
        decide (code ≤ (coloring.reverse.rotateLeft shift).toNat)

/-- The conjectured relation between A295089 and A131649. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → 3 * n ^ 2 + n + 3 = a131649 (n + 3) + 1 := by
  sorry

end OMA.S_oeis_a295089
