import Mathlib

/-!
# Different marginals invalidate a proposed probability bound

The question asserts a bound on the joint ℓ¹ distance using differences of
conditional distributions weighted by p's marginal. Without a common
marginal assumption it fails: the binary distributions below have identical
conditionals but different x-marginals. Their proposed distance is zero,
while their joint ℓ¹ distance is 1/2. Both joint arrays are nonnegative and
sum to one.

Source: https://mathoverflow.net/questions/280912
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_280912

noncomputable def p (_x _y : Fin 2) : ℝ := 1 / 4
noncomputable def q (x _y : Fin 2) : ℝ := if x = 0 then 1 / 8 else 3 / 8
noncomputable def pm (x : Fin 2) : ℝ := ∑ y, p x y
noncomputable def qm (x : Fin 2) : ℝ := ∑ y, q x y

theorem main : (∀ x y, 0 ≤ p x y ∧ 0 ≤ q x y) ∧
    (∑ x, ∑ y, p x y) = 1 ∧ (∑ x, ∑ y, q x y) = 1 ∧
    (∑ y, Real.sqrt (∑ x, pm x * (p x y / pm x - q x y / qm x) ^ 2)) = 0 ∧
    (∑ x, ∑ y, |p x y - q x y|) = 1 / 2 := by sorry

end OMA.S_mo_280912