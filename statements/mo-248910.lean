import Mathlib

/-!
# A normalized average in the Green–Tao argument

Source: https://mathoverflow.net/questions/248910

Write the numerator as `a = E[(ν - 1) 1_A]` and the denominator as `b = E[1_A]`.
The hypotheses split `a` into a term tending to zero for each fixed positive `η` and
a term uniformly `O(η)` for sufficiently large `N`. The question asks for the
corresponding `O(√η)` estimate on `a/b`, taking `N → ∞` first.
-/

namespace OMA.S_mo_248910

open Filter Topology

theorem main :
    ∀ (a b r s : ℝ → ℕ → ℝ) (C δ : ℝ), 0 ≤ C → 0 < δ →
      (∀ η N, a η N = r η N + s η N) →
      (∀ η, 0 < η → Tendsto (r η) atTop (𝓝 0)) →
      (∀ η, 0 < η → η < δ → ∀ᶠ N in atTop,
        Real.sqrt η ≤ a η N + 2 * b η N ∧ |s η N| ≤ C * η) →
      ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ η, 0 < η → η < ε →
        ∀ᶠ N in atTop, 0 < b η N ∧ |a η N / b η N| ≤ K * Real.sqrt η := by
  sorry

end OMA.S_mo_248910
