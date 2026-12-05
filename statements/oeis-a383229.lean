import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Basic

/-!
# A383229: Forward differences of record low-water marks of |sin(k)|^k

Source: https://oeis.org/A383229
Credit: @scipher888

Conjecture (Jwalin Bhatt, Aug 21 2026): every forward difference of the sequence of indices `k`
achieving a new record low-water mark of `|sin k|^k` (with `|sin 0|^0 = 1`) is a positive
integer multiple of the numerator of either a convergent (`A002485/A002486`) or a
semiconvergent to `pi`.
-/

namespace OMA.S_oeis_a383229

/-- `k` is a record low-water mark of `|sin k|^k` (in `ℝ`, `0 ^ 0 = 1` matches `lim_{x -> 0} (sin x)^x = 1`). -/
def IsRecordLow (k : ℕ) : Prop :=
  ∀ j < k, |Real.sin (k : ℝ)| ^ k < |Real.sin (j : ℝ)| ^ j

/-- `p` is the numerator of a convergent (including `1/0`) or semiconvergent of `Real.pi`. -/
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

end OMA.S_oeis_a383229
