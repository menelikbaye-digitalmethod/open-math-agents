import Mathlib

namespace OMA.S_mo_496152

/--
Title: Are word hyperbolic groups AMS-proximal?
Source: https://mathoverflow.net/questions/496152

A metric formulation of the negative answer. The visual boundary of a word
hyperbolic group is a compact metric space. `ends g x y` means that `x` and `y`
are the attracting and repelling fixed points of `g`, respectively. No special
properties of this relation are needed: the diameter obstruction applies even
if arbitrary boundary pairs are allowed.
-/
theorem main :
    ∀ (Γ B : Type) [Group Γ] [MetricSpace B] [CompactSpace B]
      (ends : Γ → B → B → Prop),
      ∃ r : ℝ, 0 < r ∧
        ¬ (∃ S : Finset Γ, ∀ γ : Γ, ∃ s ∈ S,
          ¬ IsOfFinOrder (s * γ) ∧
            ∃ x y : B, ends (s * γ) x y ∧ r ≤ dist x y) := by sorry

end OMA.S_mo_496152
