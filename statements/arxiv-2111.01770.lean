import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_arxiv_2111_01770

/-- Coefficient of the right Steenrod square on the dual of the odd-power quotient. -/
def rightSquare (exponent degree : ℕ) : ZMod 2 :=
  if degree ≤ exponent ∧ Odd (exponent - degree) then
    ((exponent - degree).choose degree : ZMod 2)
  else 0

/-- Coordinates for the second and later tower groups in positive stem 2j.
The second coordinate is the extra λ summand, which occurs only for even j. -/
def towerGroup (j : ℕ) (z : ZMod 2 × ZMod 2) : Prop :=
  ¬ Even j → z.2 = 0

def towerDifferential (j : ℕ) (x : ZMod 2) : ZMod 2 × ZMod 2 :=
  (0, if Even j then rightSquare (2 * j + 1) j * x else 0)

/-- The positive-stem H² calculation in the proof of Theorem 4.3.
Each cocycle has a unique normal form modulo boundaries, supported on
the λ₀² coordinate in stems congruent to 2 modulo 4. -/
theorem main :
    (∀ j, rightSquare (2 * j + 1) 1 = 0) ∧
    ∀ j : ℕ, 0 < j →
      (∀ c : ZMod 2, (Even j → c = 0) →
        towerGroup j (c, 0) ∧ towerDifferential j c = 0) ∧
      ∀ z : ZMod 2 × ZMod 2, towerGroup j z → towerDifferential j z.1 = 0 →
        ∃! c : ZMod 2, (Even j → c = 0) ∧
          ∃ x : ZMod 2, z = (c, 0) + towerDifferential j x := by
  sorry

end OMA.S_arxiv_2111_01770
