import Mathlib

/-!
# An explicit fixed-dimensional reduction of affine degeneracy to duplicate testing
Source: https://mathoverflow.net/questions/456910
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_456910
/-- An incidence table lists the indices lying on each affine hyperplane. -/
def bad {I H : Type} [DecidableEq I] (v : Finset I) (on : H → Finset I) (d : ℕ) : Prop :=
  ∃ h, d < (v ∩ on h).card

theorem main :
(∀ (I H : Type) [DecidableEq I] (v : Finset I) (on : H → Finset I) (d : ℕ), 0 < d →
 (∀ s, s ⊆ v → s.card=d → ∃! h, s ⊆ on h) →
 (bad v on d ↔ ∃ s t : Finset I, s ⊆ v ∧ t ⊆ v ∧ s.card=d ∧ t.card=d ∧ s≠t ∧
   ∃ h, s ⊆ on h ∧ t ⊆ on h)) ∧
(∀ (I : Type) (f g : I → ℝ) (i : I),
 (∀ a b : ℝ, (∀ j, a*f j+b*g j=0) → a=0 ∧ b=0) →
 ∃ a b : ℝ, (∃ j, a*f j+b*g j≠0) ∧ a*f i+b*g i=0 ∧
   ∀ j, f j=0 → g j=0 → a*f j+b*g j=0) := by
  sorry
end OMA.S_mo_456910
