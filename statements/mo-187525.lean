import Mathlib

/-!
# Universal matrices for monochromatic rectangle partitions

Source: https://mathoverflow.net/questions/187525/combinatorial-rectangles
Credit: @romechenko

We read the stated side length as rounded down when it is not integral.
An occurrence chooses row and column subsets and uses their induced order.
The literal all-positive-parameters question has a negative answer: for
`T = 1` both constant matrices must occur, but the host must be monochromatic.
-/

namespace OMA.S_mo_187525

/-- A partition into exactly `T` nonempty monochromatic combinatorial rectangles. -/
def HasMonochromaticPartition {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (T : ℕ) : Prop :=
  ∃ rows cols : Fin T → Finset (Fin n), ∃ color : Fin T → Bool,
    (∀ r, (rows r).Nonempty ∧ (cols r).Nonempty) ∧
    (∀ i j, ∃! r, i ∈ rows r ∧ j ∈ cols r) ∧
    ∀ r i j, i ∈ rows r → j ∈ cols r → A i j = color r

/-- The matrix `B` occurs on a row subset and column subset of `A`. -/
def Occurs {m n : ℕ} (B : Matrix (Fin m) (Fin m) Bool)
    (A : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ (rows cols : Fin m → Fin n), StrictMono rows ∧ StrictMono cols ∧
    ∀ i j, A (rows i) (cols j) = B i j

def HasUniversalHost (T m : ℕ) (c d : ℝ) : Prop :=
  let n := ⌊Real.rpow 2 (Real.rpow (Real.logb 2 (m : ℝ)) c)⌋₊
  ∃ (A : Matrix (Fin n) (Fin n) Bool) (k : ℕ),
    (k : ℝ) = Real.rpow (T : ℝ) d ∧ HasMonochromaticPartition A k ∧
    ∀ B : Matrix (Fin m) (Fin m) Bool, HasMonochromaticPartition B T → Occurs B A

theorem main :
    ¬ ∀ T : ℕ, 0 < T → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ m : ℕ, 0 < m → HasUniversalHost T m c d := by
  sorry

end OMA.S_mo_187525
