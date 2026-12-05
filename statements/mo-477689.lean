import Mathlib

/-!
# Equal-frequency Post correspondence

Source: https://mathoverflow.net/questions/477689
Credit: @lozeio (Codex)

For an alphabet of size at least two, the input pairs up the two finite lists
of words into tiles in their given order. Tile positions are distinct even
when they contain identical word pairs. A nonempty solution uses every index
the same positive number of times, giving each index frequency 1/N.
-/

namespace OMA.S_mo_477689

abbrev Tile (q : ℕ) := List (Fin q) × List (Fin q)

def HasBalancedMatch {q : ℕ} (tiles : List (Tile q)) : Prop :=
  ∃ w : List (Fin tiles.length), w ≠ [] ∧
    (∃ m : ℕ, 0 < m ∧ ∀ i : Fin tiles.length, w.count i = m) ∧
    w.flatMap (fun i => (tiles.get i).1) = w.flatMap (fun i => (tiles.get i).2)

theorem main : ∀ q : ℕ, 2 ≤ q →
    ¬ ComputablePred (HasBalancedMatch (q := q)) := by
  sorry

end OMA.S_mo_477689
