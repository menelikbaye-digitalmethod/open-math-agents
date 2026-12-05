import Mathlib

/-!
# Erdős Problem 1011

Source: https://www.erdosproblems.com/1011
Original source: https://www.renyi.hu/~p_erdos/1971-25.pdf (p. 98, item 3)
Credit: @neoKMS0

Determine the least edge count that forces a triangle in every `n`-vertex
simple graph of chromatic number at least `r`.

`main` specifies the correctness condition for a proposed formula `f`. A
solution to the determination problem must supply an explicit formula for `f`.
An abstract existence proof obtained from the well-ordering of `ℕ` alone leaves
the values undetermined. When there are no triangle-free graphs of the required
order and chromatic number, the least threshold is `0`.
-/

namespace OMA.S_erdos_1011

/-- The edge counts at or above which a graph with chromatic number at least `r`
must contain a triangle. -/
def forcingThresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard →
    (r : ℕ∞) ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

/-- A formula for the exact triangle-forcing threshold for every `r` and `n`. -/
theorem main : ∃ f : ℕ → ℕ → ℕ, ∀ r n : ℕ, IsLeast (forcingThresholds r n) (f r n) := by
  sorry

end OMA.S_erdos_1011
