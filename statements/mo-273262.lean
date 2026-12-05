import Mathlib

/-!
# The number of Sylow subgroups

The question asks when a monoid algebra is symmetric and representation-finite; for a group algebra the
answer depends on its Sylow `p`-subgroups (cyclic or not). Formalized here: Sylow's counting theorem for
those subgroups: the number of Sylow `p`-subgroups of a finite group is `≡ 1 (mod p)`.

Source: https://mathoverflow.net/questions/273262
-/

namespace OMA.S_mo_273262

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  sorry

end OMA.S_mo_273262
