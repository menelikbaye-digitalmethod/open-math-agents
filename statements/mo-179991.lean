import Mathlib

/-!
# $q$-deformations of fundamental equation of information and entropies

Source: https://mathoverflow.net/questions/179991
Credit: @marcusbuffett
-/

namespace OMA.S_mo_179991

open scoped BigOperators

open Real

/-- Use the sign convention consistent with the post's Shannon limit and
product rule: the q-logarithm divides by 1 - q. -/
noncomputable def qInformation (q p : ℝ) : ℝ := (p ^ (q - 1) - 1) / (1 - q)

noncomputable def powerSum (q x : ℝ) : ℝ := x ^ q + (1 - x) ^ q

noncomputable def tsallis (q x : ℝ) : ℝ := (powerSum q x - 1) / (1 - q)

noncomputable def renyi (q x : ℝ) : ℝ := Real.log (powerSum q x) / (1 - q)

/-- Event information has a deformed product rule. The two binary entropies
satisfy their corresponding grouping equations on the probability simplex. -/
theorem main : ∀ q : ℝ, q ≠ 1 →
    (∀ p r : ℝ, 0 < p → 0 < r →
      qInformation q (p * r) = qInformation q p + qInformation q r +
        (1 - q) * qInformation q p * qInformation q r) ∧
    (∀ x : ℝ, 0 < x → x < 1 →
      tsallis q x = x * qInformation q x + (1 - x) * qInformation q (1 - x)) ∧
    (∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → x + y ≤ 1 →
      (0 < q ∨ (0 < x ∧ 0 < y ∧ x + y < 1)) →
      (tsallis q x + (1 - x) ^ q * tsallis q (y / (1 - x)) =
        tsallis q y + (1 - y) ^ q * tsallis q (x / (1 - y))) ∧
      (Real.exp ((1 - q) * renyi q x) +
        (1 - x) ^ q * (Real.exp ((1 - q) * renyi q (y / (1 - x))) - 1) =
       Real.exp ((1 - q) * renyi q y) +
        (1 - y) ^ q * (Real.exp ((1 - q) * renyi q (x / (1 - y))) - 1))) := by
  sorry

end OMA.S_mo_179991
