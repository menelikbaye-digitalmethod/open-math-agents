import Mathlib

/-!
# Properties of the optimal decomposition for the $K$-functional between $\ell_1$ and $\ell_2$

Source: https://mathoverflow.net/questions/248921
Credit: @marcusbuffett
-/

namespace OMA.S_mo_248921

open scoped BigOperators

/- The question explicitly allows nonincreasing nonnegative sequences of finite
support. We index the positive support by `Fin n`. In a minimizing decomposition
the two summands vanish off that support, since dropping a nonzero cancelling
tail strictly decreases the objective. -/

noncomputable def l1 {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i, |u i|

noncomputable def l2 {n : ℕ} (u : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, (u i)^2)

def Optimal {n : ℕ} (a u v : Fin n → ℝ) (t : ℝ) : Prop :=
  u + v = a ∧ ∀ w : Fin n → ℝ, l1 u + t * l2 v ≤ l1 (a - w) + t * l2 w

/-- Bounds in terms of the deficit from the limiting value of the K-functional.
The lower bound applies to any common positive lower bound for the support. -/
theorem main : ∀ (n : ℕ) (a u v : Fin n → ℝ) (t : ℝ),
    Antitone a → (∀ i, 0 < a i) → 0 < t → Optimal a u v t →
    let x := l1 u
    let y := l2 v
    let η := l1 a - (x + t * y)
    (0 ≤ η ∧ η ≤ (Real.sqrt n - t) * y) ∧
    (∀ δ : ℝ, 0 ≤ δ → (∀ i, δ ≤ a i) →
        (Real.sqrt n - t) * (Real.sqrt n * δ) ≤ η) ∧
    (Real.sqrt n < t → x = l1 a ∧ y = 0) := by
  sorry

end OMA.S_mo_248921
