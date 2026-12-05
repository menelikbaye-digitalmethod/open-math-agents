import Mathlib

/-!
# A125758: fixed points of finite Collatz-map compositions

Source: https://oeis.org/A125758

For a positive integer `m`, reverse its binary digits and interpret `0` as
`x -> x/2` and `1` as `x -> 3x + 1`.  The OEIS entry conjectures that the
positive integer fixed points of any such finite composition are precisely
the positive integers congruent to `4` or `7` modulo `9`.
-/

namespace OMA.S_oeis_a125758

/-- Apply one reversed binary digit as a real-valued Collatz map. -/
noncomputable def applyBit (b : ℕ) (x : ℝ) : ℝ :=
  if b = 0 then x / 2 else if b = 1 then 3 * x + 1 else x

/-- Apply a reversed binary word from left to right. -/
noncomputable def applyWord : List ℕ → ℝ → ℝ
  | [], x => x
  | b :: bs, x => applyWord bs (applyBit b x)

/-- A positive integer fixed point of the composition encoded by `m`. -/
noncomputable def HasPositiveFixedPoint (m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ applyWord (Nat.digits 2 m).reverse (k : ℝ) = k

/-- The conjectured classification of fixed-point values. -/
theorem main : ∀ k : ℕ, 0 < k →
    ((∃ m : ℕ, 0 < m ∧ HasPositiveFixedPoint m ∧
        applyWord (Nat.digits 2 m).reverse (k : ℝ) = k) ↔
      k % 9 = 4 ∨ k % 9 = 7) := by
  sorry

end OMA.S_oeis_a125758
