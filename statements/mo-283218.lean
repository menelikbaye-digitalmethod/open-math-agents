import Mathlib

namespace OMA.S_mo_283218

noncomputable def information (p : ℝ) : ℝ := -Real.logb 2 p

noncomputable def entropy {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  ∑ a, p a * information (p a)

noncomputable def mass {r n : ℕ} (p : Fin r → ℝ) (w : Fin n → Fin r) : ℝ :=
  ∏ i, p (w i)

noncomputable def fluctuation {r n : ℕ} (p : Fin r → ℝ) (w : Fin n → Fin r) : ℝ :=
  ∑ i, (information (p (w i)) - entropy p)

theorem main :
    ∀ (r : ℕ) (p : Fin r → ℝ), (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
    ∀ (n : ℕ), 0 < n → ∀ ε : ℝ, 0 < ε →
      (∑ w : Fin n → Fin r, if mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
          (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w then mass p w else 0) ≤
        (∑ a, p a * (information (p a) - entropy p) ^ 2) / ((n : ℝ) * ε ^ 2) := by
  sorry

end OMA.S_mo_283218
