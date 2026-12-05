import Mathlib

/-!
The question asks for conditions under which the relative homotopy group π₂(M, X) is abelian. This
file states the absolute fact the relative case is compared with: for every space X and base point
x, the second homotopy group π₂(X, x) is abelian.

Source: https://mathoverflow.net/questions/294006
-/

namespace OMA.S_mo_294006

/-- The second homotopy group is abelian. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] (x : X) (a b : HomotopyGroup (Fin 2) X x),
    a * b = b * a := by
  sorry

end OMA.S_mo_294006
