import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# OEIS A373650: modular residue conjecture for consecutive group counts

Source: https://oeis.org/A373650

OEIS A373650 consists of integers `k` such that there are exactly `i` groups
of order `k + i` up to isomorphism for `i = 1, 2, 3, 4`.

In a May 2025 comment on A373650, Robin Jones conjectured that for every prime
`p > 3`, no term of A373650 is congruent to `p - 2` modulo `p`.
-/

namespace OMA.S_oeis_a373650

/-- Two group structures on `Fin n` are isomorphic if there is a `MulEquiv` between them. -/
def groupIsoSetoid (n : ℕ) : Setoid (Group (Fin n)) where
  r g₁ g₂ := Nonempty (@MulEquiv (Fin n) (Fin n) g₁.toMul g₂.toMul)
  iseqv :=
    { refl := fun g => ⟨@MulEquiv.refl (Fin n) g.toMul⟩
      symm := fun {g₁ g₂} ⟨e⟩ => ⟨@MulEquiv.symm (Fin n) (Fin n) g₁.toMul g₂.toMul e⟩
      trans := fun {g₁ g₂ g₃} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨@MulEquiv.trans (Fin n) (Fin n) (Fin n) g₁.toMul g₂.toMul g₃.toMul e₁ e₂⟩ }

/-- The number of groups of order `n` up to isomorphism (OEIS A000001). -/
noncomputable def numGroups (n : ℕ) : ℕ :=
  Nat.card (Quotient (groupIsoSetoid n))

/-- Membership in OEIS A373650: there are `i` groups of order `k + i` up to isomorphism
for `i = 1, 2, 3, 4`. -/
def isTerm (k : ℕ) : Prop :=
  numGroups (k + 1) = 1 ∧
  numGroups (k + 2) = 2 ∧
  numGroups (k + 3) = 3 ∧
  numGroups (k + 4) = 4

theorem main : ∀ k p : ℕ, isTerm k → p.Prime → 3 < p → k % p ≠ p - 2 := by
  sorry

end OMA.S_oeis_a373650
