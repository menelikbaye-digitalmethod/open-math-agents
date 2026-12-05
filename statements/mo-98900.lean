import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

/-!
# Critical-strip zeros of a symmetric Hurwitz zeta sum

https://mathoverflow.net/questions/98900

The question observes that the sum at shifts a and 1 - a appears to have exactly
the Riemann zeta zeros in the open critical strip only at four listed shifts.
We state this apparent classification for real shifts strictly between zero and one.
-/

namespace OMA.S_mo_98900

open HurwitzZeta

theorem main :
    ∀ a : ℝ, 0 < a → a < 1 →
      ((∀ s : ℂ, 0 < s.re → s.re < 1 →
        (hurwitzZeta (a : UnitAddCircle) s +
          hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) s = 0 ↔ riemannZeta s = 0)) ↔
        a = 1 / 2 ∨ a = 1 / 3 ∨ a = 1 / 4 ∨ a = 1 / 6) := by
  sorry

end OMA.S_mo_98900
