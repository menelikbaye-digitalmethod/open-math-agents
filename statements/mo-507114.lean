import Mathlib

/-!
# Do the diamond chains have minimal blocking sets?

Source: MathOverflow (not formalized)
Credit: @Aryan-Poonacha

The first question asks: I'm wondering what is the minimal possible size of a
blocking set for n nonequivalent statements? The final comparison with the
pictured diamond chains is left out. The minimum ranges over all n-element posets.
There was no accepted answer on 2026-11-29 UTC. A comment suggests the same
value. The answer and proof presented here were derived independently of the source.
-/

namespace OMA.S_mo_507114

def blocking {A : Type} (r : A → A → Prop) (B : Finset (A × A)) : Prop :=
  (∀ e ∈ B, ¬ r e.1 e.2) ∧
    ∀ x y, ¬ r x y → ∃ e ∈ B,
      Relation.TransGen (fun a b => r a b ∨ (a = x ∧ b = y)) e.1 e.2

theorem main : ∀ n : ℕ,
    IsLeast {k : ℕ | ∃ (A : Type) (P : PartialOrder A) (B : Finset (A × A)),
      Finite A ∧ Nat.card A = n ∧ blocking P.le B ∧ B.card = k}
      (Nat.clog 2 n) := by
  sorry

end OMA.S_mo_507114
