import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Algebraic limits of roots-of-unity product equations

Source: https://mathoverflow.net/questions/515087 (John C)
Credit: @OriRune

This is the rational-function conjecture in the post. A pole-free rational
function is represented by a numerator and a denominator whose denominator
has no zero on the unit circle. Common factors may first be canceled.
-/

namespace OMA.S_mo_515087

/-- The equation for order `n + 1`. The powers numbered from `0` through `n`
give the same factors as those numbered from `1` through `n + 1`. -/
def IsSolution (p q : Polynomial ℂ) (n : ℕ) (ζ : ℂ) (x : ℝ) : Prop :=
  (∏ k : Fin (n + 1), ((x : ℂ) + p.eval (ζ ^ k.val) / q.eval (ζ ^ k.val))) = 1

theorem main :
    ∀ p q : Polynomial ℂ,
      (∀ k, IsAlgebraic ℚ (p.coeff k)) →
      (∀ k, IsAlgebraic ℚ (q.coeff k)) →
      (∀ c : ℂ, p ≠ Polynomial.C c * q) →
      (∀ z : ℂ, Complex.normSq z = 1 → q.eval z ≠ 0) →
      ∀ ζ : ℕ → ℂ, (∀ n, IsPrimitiveRoot (ζ n) (n + 1)) →
        (∃ B : ℕ, ∀ n, ∃ s : Finset ℝ,
          s.card ≤ B ∧ ∀ x, x ∈ s ↔ IsSolution p q n (ζ n) x) →
        ∀ x : ℕ → ℝ, (∀ n, IsSolution p q n (ζ n) (x n)) →
          ∀ a : ℝ, Filter.Tendsto x Filter.atTop (nhds a) → IsAlgebraic ℚ a := by
  sorry

end OMA.S_mo_515087
