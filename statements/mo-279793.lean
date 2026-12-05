import Mathlib

/-!
# When is the rank 2 free metabelian group of exponent n center free?

Source: https://mathoverflow.net/questions/279793

Let `M n` be the rank 2 free metabelian group of exponent `n`, defined as the quotient of
the free group on two generators by the second derived subgroup and the normal closure of
all `n`-th powers. For every `n ≥ 1`, `M n` has trivial center if and only if `n = 1`.
-/

namespace OMA.S_mo_279793

/-- The rank 2 free metabelian group of exponent `n`. -/
abbrev M (n : ℕ) : Type :=
  FreeGroup (Fin 2) ⧸
    (derivedSeries (FreeGroup (Fin 2)) 2 ⊔
      Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin 2)})

/-- For `n ≥ 1`, the rank 2 free metabelian group of exponent `n` is center-free iff `n = 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (Subgroup.center (M n) = ⊥ ↔ n = 1) := by
  sorry

end OMA.S_mo_279793
