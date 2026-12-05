import Mathlib

namespace OMA.S_oeis_a097877

/-- Boolean words use true for up and false for down. -/
def IsDyck (w : List Bool) : Prop :=
  w.count true = w.count false ∧
    ∀ j ≤ w.length, (w.take j).count false ≤ (w.take j).count true

def IsPrimitive (w : List Bool) : Prop :=
  w ≠ [] ∧ IsDyck w ∧
    ∀ j : ℕ, 0 < j → j < w.length → ¬ IsDyck (w.take j)

/-- A Tamari rotation at ground level in Pallo's comb order. -/
def Rotation (p q : List Bool) : Prop :=
  ∃ a e b : List Bool, IsDyck (a ++ [false]) ∧ IsPrimitive e ∧ IsDyck b ∧
    p = a ++ [false] ++ e ++ b ∧ q = a ++ e ++ [false] ++ b

def CombLE (p q : List Bool) : Prop := Relation.ReflTransGen Rotation p q

def IsCover (q p : List Bool) : Prop :=
  q ≠ p ∧ CombLE q p ∧
    ∀ z : List Bool, CombLE q z → CombLE z p → z = q ∨ z = p

/-- Number the components by their starting positions at ground level. -/
def StartsLargeComponent (w : List Bool) (i : ℕ) : Prop :=
  IsDyck (w.take i) ∧
    ∃ j : ℕ, i + 2 < j ∧ j ≤ w.length ∧ IsPrimitive ((w.drop i).take (j - i))

/-- The conjecture in A097877 compares the two row distributions by semilength.
Source: https://oeis.org/A097877 -/
theorem main :
    ∀ n k : ℕ,
      {w : List Bool | IsDyck w ∧ w.length = 2 * n ∧
        {q : List Bool | IsCover q w}.ncard = k}.ncard =
      {w : List Bool | IsDyck w ∧ w.length = 2 * n ∧
        {i : ℕ | StartsLargeComponent w i}.ncard = k}.ncard := by
  sorry

end OMA.S_oeis_a097877
