import Mathlib

/-!
# A nonplanar survivor of the maximum matching edge-removal rule

Source: https://mathoverflow.net/questions/357758
Credit: @marcusbuffett

An ordered quadruple specifies the matching (a,b),(c,d). Its two competitors
are (a,c),(b,d) and (a,d),(b,c). If it strictly beats both and (a,b) is heavier
than (c,d), the rule deletes (a,b). The statement gives a six-vertex
counterexample in which all nine edges between the triples {0,1,2} and
{3,4,5} survive. The resulting K₃,₃ subgraph certifies nonplanarity.
-/

namespace OMA.S_mo_357758

abbrev DistinctFour (a b c d : Fin 6) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

abbrev Wins {T : Type} [Add T] [LT T] (w : Fin 6 → Fin 6 → T)
    (a b c d : Fin 6) : Prop :=
  w a c + w b d < w a b + w c d ∧ w a d + w b c < w a b + w c d

abbrev Removed (w : Fin 6 → Fin 6 → ℝ) (a b : Fin 6) : Prop :=
  ∃ c, ∃ d, DistinctFour a b c d ∧ Wins w a b c d ∧ w c d < w a b

theorem main : ∃ w : Fin 6 → Fin 6 → ℝ,
    (∀ a b, w a b = w b a) ∧
    (∀ a b c d, a < b → c < d → (a ≠ c ∨ b ≠ d) → w a b ≠ w c d) ∧
    (∀ a b c d, DistinctFour a b c d →
      Wins w a b c d ∨ Wins w a c b d ∨ Wins w a d b c) ∧
    (∀ a b, a.val < 3 → 3 ≤ b.val → ¬ Removed w a b) := by
  sorry

end OMA.S_mo_357758
