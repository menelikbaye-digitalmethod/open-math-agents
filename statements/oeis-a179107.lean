import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Defs

/-!
# OEIS A179107: record minima of positive square-minus-cube gaps

Source: https://oeis.org/A179107
Credit: @munichconnection

As in the related OEIS A179386, a record minimum is read from larger values of `x`:
it is minimal at its own `x` and strictly smaller than any admissible gap at a larger `x`.
We use the squarefreeness and cubefreeness conditions in the description of A179107.
Its sample program omits these conditions, and the companion lists include `y = 312`
for the gap `8`, although `2 ^ 3` divides `312`.
-/

namespace OMA.S_oeis_a179107

/-- `d` is an admissible positive gap at the base `x` of the cube. -/
def HasGap (x d : ℕ) : Prop :=
  0 < x ∧ Squarefree x ∧ 0 < d ∧
    ∃ y : ℕ, (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ y) ∧ y ^ 2 = x ^ 3 + d

/-- A record gap is attained and is a strict minimum against all later bases. -/
def IsRecordGap (d : ℕ) : Prop :=
  ∃ x : ℕ, HasGap x d ∧
    (∀ e : ℕ, HasGap x e → d ≤ e) ∧
    (∀ z e : ℕ, x < z → HasGap z e → d < e)

/-- The least record value above `previous`, with no intervening record value. -/
def NextRecordGap (previous next : ℕ) : Prop :=
  IsLeast {d : ℕ | previous < d ∧ IsRecordGap d} next

/-- The four conjectured records following the last value listed in A179107. -/
theorem main :
    NextRecordGap 117073 4401169 ∧ NextRecordGap 4401169 87002345 ∧
      NextRecordGap 87002345 193234265 ∧ NextRecordGap 193234265 497218657 := by
  sorry

end OMA.S_oeis_a179107
