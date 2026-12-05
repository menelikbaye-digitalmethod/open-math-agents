import Mathlib

/-!
# Centers of derived subgroups of finitely generated amenable groups

Source: https://mathoverflow.net/questions/130367
Credit: @marcusbuffett

The question asks if the derived subgroups of a finitely generated amenable
group eventually have nontrivial center. Amenability uses the invariant
finitely additive probability definition for discrete groups.
-/

namespace OMA.S_mo_130367

def Amenable (G : Type) [Group G] : Prop :=
  ∃ m : Set G → ℝ,
    (∀ s, 0 ≤ m s) ∧ m Set.univ = 1 ∧
    (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
    (∀ (g : G) (s : Set G), m ((fun h => g * h) ⁻¹' s) = m s)

theorem main : ¬ (∀ (G : Type) [Group G] [Group.FG G], Amenable G →
    ∃ N : ℕ, ∀ n ≥ N, Subgroup.center (derivedSeries G n) ≠ ⊥) := by sorry

end OMA.S_mo_130367
