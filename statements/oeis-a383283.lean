import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Basic

/-!
# A383283: Indices of record low-water marks of the sequence abs((cos(k))^k).

Source: https://oeis.org/A383283
Credit: @scipher888

Conjecture (Jwalin Bhatt, Aug 20 2026): Every forward difference of this sequence is a positive
integer multiple of the numerator of either a convergent (A002485/A002486) or a semiconvergent
to Pi.
-/

namespace OMA.S_oeis_a383283

/-- `k` is a record low-water mark of `|cos(k)^k|` (at `k = 0`, `|cos(0)^0| = 1`). -/
def IsRecordLow (k : ℕ) : Prop :=
  ∀ j < k, |Real.cos (k : ℝ) ^ k| < |Real.cos (j : ℝ) ^ j|

/-- `p` is the numerator of a convergent (including `1/0` as in A002485/A002486) or a
semiconvergent to `Real.pi`. -/
def IsPiConvOrSemiconvNum (p : ℕ) : Prop :=
  let g := GenContFract.of Real.pi
  (∃ n : ℕ, (p : ℝ) = (g.contsAux n).a) ∨
  (∃ (n : ℕ) (gp : GenContFract.Pair ℝ) (c : ℕ),
    g.s.get? n = some gp ∧ 1 ≤ c ∧ (c : ℝ) < gp.b ∧
    (p : ℝ) = (g.contsAux n).a + (c : ℝ) * (g.contsAux (n + 1)).a)

theorem main :
    ∀ k₁ k₂ : ℕ, k₁ < k₂ → IsRecordLow k₁ → IsRecordLow k₂ →
      (∀ j : ℕ, k₁ < j → j < k₂ → ¬ IsRecordLow j) →
      ∃ m p : ℕ, 0 < m ∧ IsPiConvOrSemiconvNum p ∧ k₂ - k₁ = m * p := by
  sorry

end OMA.S_oeis_a383283
