import Mathlib

/-! Source: https://mathoverflow.net/questions/225964 .
A criterion for normality of an equalizer, expressed in the target group. -/
namespace OMA.S_mo_225964

theorem main : ∀ (G H : Type) [Group G] [Group H] (f g : G →* H),
    (f.eqLocus g).Normal ↔
      ∀ a x : G, f x = g x → Commute ((g a)⁻¹ * f a) (f x) := by
  sorry

end OMA.S_mo_225964
