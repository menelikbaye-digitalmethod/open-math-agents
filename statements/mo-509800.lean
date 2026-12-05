import Mathlib

/-!
# Groups with invariably generated proper subgroups

Source: Ahmet Arikan, https://mathoverflow.net/questions/509800 (CC BY-SA).
Credit: @SantaDemolisher
-/

namespace OMA.S_mo_509800

/-- For each proper subgroup there is an element outside all of its conjugates. -/
def InvariablyGenerated (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → ∃ x : G, ∀ g : G, g⁻¹ * x * g ∉ H

/-- With the prime fixed, ask for a locally finite perfect p-group which
fails invariable generation but whose proper subgroups all have it. -/
theorem main : ∀ p : ℕ, p.Prime →
    ∃ (G : Type) (_ : Group G),
      (∀ H : Subgroup G, H.FG → Finite H) ∧ Group.IsPerfect G ∧ IsPGroup p G ∧
      ¬ InvariablyGenerated G ∧ ∀ H : Subgroup G, H ≠ ⊤ → InvariablyGenerated H := by
  sorry

end OMA.S_mo_509800
