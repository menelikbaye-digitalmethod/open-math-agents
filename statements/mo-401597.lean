import Mathlib

open scoped BigOperators
open Matrix

namespace OMA.S_mo_401597

abbrev Tensor4 := (Fin 4 → Fin 3) → ℂ

/-- The sums of three pure tensors include sums of fewer than three by zero padding. -/
def pureSum (u : Fin 3 → Fin 4 → Fin 3 → ℂ) : Tensor4 :=
  fun x => ∑ k, ∏ j, u k j (x j)

/-- Each mask describes the indices on the row side of a flattening. -/
def flatten (A : Tensor4) (mask : Fin 4 → Bool) :
    Matrix ({i : Fin 4 // mask i = true} → Fin 3)
      ({i : Fin 4 // mask i = false} → Fin 3) ℂ :=
  Matrix.of fun row col =>
    A (fun i => if h : mask i = true then row ⟨i, h⟩
      else col ⟨i, Bool.eq_false_of_not_eq_true h⟩)

def threeSlices : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![1, Matrix.single 0 1 1, Matrix.single 1 0 1]

/-- The fourth factor is the first coordinate vector. -/
def exampleTensor : Tensor4 :=
  fun x => if x 3 = 0 then threeSlices (x 0) (x 1) (x 2) else 0

/-- Every flattening has rank at most three, while the border rank exceeds three. -/
theorem main : (∀ mask : Fin 4 → Bool, (flatten exampleTensor mask).rank ≤ 3) ∧
    exampleTensor ∉ closure (Set.range pureSum) := by
  sorry

end OMA.S_mo_401597
