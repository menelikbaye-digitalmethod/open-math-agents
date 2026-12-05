import Mathlib

/-! Source: https://mathoverflow.net/questions/466097 -/

namespace OMA.S_mo_466097

/-- The row on the second block of variables obtained by fixing the first block. -/
def row {p q : ℕ} (a : Matrix (Fin p) (Fin q) (ZMod 2))
    (c : Fin p → ZMod 2) (j : Fin q) : ZMod 2 :=
  ∑ i, c i * a i j

/-- It suffices to enumerate assignments to one block. At each assignment,
Gaussian elimination tests whether the row with right-hand side 1 lies
outside the span of the rows with right-hand side 0. -/
theorem main :
    ∀ (p q m : ℕ) (a : Fin m → Matrix (Fin p) (Fin q) (ZMod 2))
      (b : Matrix (Fin p) (Fin q) (ZMod 2)),
      (∃ (c : Fin p → ZMod 2) (d : Fin q → ZMod 2),
        (∀ k, (∑ j, row (a k) c j * d j) = 0) ∧ (∑ j, row b c j * d j) = 1) ↔
      ∃ c : Fin p → ZMod 2, row b c ∉
        Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c)) := by sorry

end OMA.S_mo_466097
