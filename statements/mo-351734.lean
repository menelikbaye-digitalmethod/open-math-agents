import Mathlib

/-!
# Degrees of minimal polynomials in a finite extension

Source: https://mathoverflow.net/questions/351734
Credit: @zarnab222-dev

The question opens with the finite-degree case it wants to generalise: If E/F is algebraic
extension of finite degree n, then if alpha in E is an element, then the degree of minimal
polynomial m_alpha for alpha is at most n. Even better, deg m_alpha divides n. This file states
both assertions for every finite extension of fields E/F, with n = finrank F E and m_alpha the
minimal polynomial `minpoly F alpha`. The question proper, about infinite extensions, is not
addressed.
-/

namespace OMA.S_mo_351734

theorem main : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (α : E),
    (minpoly F α).natDegree ≤ Module.finrank F E ∧
      (minpoly F α).natDegree ∣ Module.finrank F E := by
  sorry

end OMA.S_mo_351734
