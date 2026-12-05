import Mathlib

/-! Source: https://mathoverflow.net/questions/474082 -/

namespace OMA.S_mo_474082

open Set

def Covered (a b c : ℝ) (x : Set.Icc a c) : Prop :=
  x.val ∈ Set.Icc a b ∪ Set.Icc b c

def RestrictionInjective (a b c : ℝ) (S : Type) : Prop :=
  ∀ f g : Set.Icc a c → S, (∀ x, Covered a b c x → f x = g x) → f = g

/-- Stable equality suffices for gluing agreement, and agreement for all codomains is equivalent to the interval covering assertion. -/
theorem main : ∀ a b c : ℝ, a ≤ b → b ≤ c →
  (∀ (S : Type), (∀ u v : S, (¬ ¬ u = v) → u = v) →
    RestrictionInjective a b c S) ∧
  ((∀ S : Type, RestrictionInjective a b c S) ↔ (∀ x, Covered a b c x)) := by sorry

end OMA.S_mo_474082
