import Mathlib

/-!
# Absence of exceptional conductors for primitive quadratic characters

Source: https://mathoverflow.net/questions/322073

We formalize the conjecture mentioned at the end of Thomas Bloom's post
that there are no exceptional conductors for some fixed positive absolute
constant.
-/

namespace OMA.S_mo_322073

theorem main : ∃ c : ℝ, 0 < c ∧
    ∀ {q : ℕ}, 2 ≤ q → (hn : NeZero q) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.IsQuadratic →
        ∀ β : ℝ, 1 - c / Real.log (q : ℝ) < β → β < 1 →
          χ.LFunction (β : ℂ) ≠ 0 := by
  sorry

end OMA.S_mo_322073
