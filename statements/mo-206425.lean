import Mathlib
/-!
# A forbidden region for two labels of a square standard Young tableau
Source: https://mathoverflow.net/questions/206425
Credit: @RGerhardt-Pressmind.

A strictly row/column increasing bijective labelling embeds each closed
rectangle of cells injectively into the corresponding interval of labels.
Consequently the joint probability is zero throughout the stated region.
The statement concerns this support obstruction rather than general asymptotics.
-/
namespace OMA.S_mo_206425
abbrev Cell (n : ℕ) := Fin n × Fin n
theorem main : ∀ {n : ℕ} (a b : Cell n) (x y : ℕ),
    y + 1 - x <
      (b.1.val + 1 - a.1.val) * (b.2.val + 1 - a.2.val) →
    ¬ ∃ T : Cell n ↪ ℕ, Monotone T ∧ T a = x ∧ T b = y := by
  sorry
end OMA.S_mo_206425
