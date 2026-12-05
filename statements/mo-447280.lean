import Mathlib

/-!
# Numbers of open sets of topologies on a finite set

Source: https://mathoverflow.net/questions/447280
Credit: @marcusbuffett

For a topology on an n-element set X (n > 1) with exactly m open sets, the question asks what
can be said about m. The asker notes 2 ≤ m ≤ 2^n and that for n = 3 the value m = 7 is not
attained, and for n = 4 the values 13 and 15 are not attained.

The statement is the classical gap theorem behind these examples: apart from the discrete
topology (m = 2^n), every topology on an n-element set has at most 3 · 2^(n-2) open sets, and
this value is attained.
-/

namespace OMA.S_mo_447280

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ t : TopologicalSpace (Fin n),
      {s : Set (Fin n) | @IsOpen (Fin n) t s}.ncard = 2 ^ n ∨
        {s : Set (Fin n) | @IsOpen (Fin n) t s}.ncard ≤ 3 * 2 ^ (n - 2)) ∧
    ∃ t : TopologicalSpace (Fin n), {s : Set (Fin n) | @IsOpen (Fin n) t s}.ncard = 3 * 2 ^ (n - 2) := by
  sorry

end OMA.S_mo_447280
