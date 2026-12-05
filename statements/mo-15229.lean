import Mathlib
/-! # In what way do exact sequences of Lie ideals integrate to the category of groups?
https://mathoverflow.net/questions/15229

Take the abelian rational Lie algebra ℚ × ℚ (e.g. with discrete topology).
Its two coordinate axes are complementary proper ideals. BCH is addition,
so their groups are copies of the additive rationals and the intersection
group is trivial. The canonical map from their coproduct cannot be injective.
-/
namespace OMA.S_mo_15229
abbrev QG := Multiplicative ℚ

theorem main : ∀ (B : Type) [Group B] (i j : QG →* B),
    (∀ (H : Type) [Group H] (u v : QG →* H), ∃ f : B →* H,
      f.comp i = u ∧ f.comp j = v) →
    ∀ p : B →* QG × QG, (∀ a, p (i a) = (a,1)) →
      (∀ a, p (j a) = (1,a)) → ¬ Function.Injective p := by sorry
end OMA.S_mo_15229
