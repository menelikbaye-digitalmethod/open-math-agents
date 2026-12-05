import Mathlib

open scoped BigOperators

namespace OMA.S_mo_265118

/-- A basis vector is a nonempty coordinatewise product of words of a binary
linear code exactly when its coordinate functional is nonzero and distinct
from every other coordinate functional on the code. -/
theorem main :
    ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n),
      (∃ T : Finset C, T.Nonempty ∧
        (fun j => ∏ c ∈ T, c.val j) = Pi.single i 1) ↔
      (∃ c : C, c.val i = 1) ∧ ∀ j ≠ i, ∃ c : C, c.val i ≠ c.val j := by
  sorry

end OMA.S_mo_265118
