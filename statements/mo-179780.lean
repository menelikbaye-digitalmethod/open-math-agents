import Mathlib

/-!
# A compactification of the non-negative rationals with the discrete topology

Source: https://mathoverflow.net/questions/179780
Credit: @marcusbuffett

Partition the discrete nonnegative rationals into the slices [n,n+1).
The compactification is the one-point compactification of the disjoint
union of the Stone–Čech compactifications of those slices. The
continuous functions vanishing at the added point restrict precisely to
the bounded functions on the discrete set vanishing uniformly in the
tail of the slices.
-/

namespace OMA.S_mo_179780

open scoped OnePoint

theorem main :
    ∀ (slice : ℕ → Type) [∀ n, TopologicalSpace (slice n)]
      [∀ n, DiscreteTopology (slice n)] (f : (Σ n, slice n) → ℂ),
      ((∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : slice n, ‖f ⟨n,x⟩‖ < ε) ↔
      ∃! F : C(OnePoint (Σ n, StoneCech (slice n)), ℂ),
        F ∞ = 0 ∧ ∀ n (x : slice n), F ↑(⟨n, stoneCechUnit x⟩ :
          Σ n, StoneCech (slice n)) = f ⟨n,x⟩ := by
  sorry

end OMA.S_mo_179780
