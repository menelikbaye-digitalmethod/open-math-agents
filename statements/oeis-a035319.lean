import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

namespace OMA.S_oeis_a035319

-- OEIS A035319. Rooted orientable maps of genus n with one vertex, one face and 2n edges.
-- The unique vertex rotation is the standard cycle on the 4n darts, rooted at dart 0, so a
-- map is a fixed-point-free edge involution whose face permutation sigma * alpha is one cycle.
-- The comment of Eric M. Rains records the formula below as the apparent value of this count.
def MapInvol (g : ℕ) : Type :=
  { α : Equiv.Perm (Fin (4 * (g + 1))) //
      α * α = 1 ∧
      (∀ x, α x ≠ x) ∧
      (α * finRotate (4 * (g + 1))).IsCycle ∧
      ∀ x, (α * finRotate (4 * (g + 1))) x ≠ x }

noncomputable def mapCount : ℕ → ℕ
  | 0 => 1
  | g + 1 => Nat.card (MapInvol g)

def oddDoubleFact (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (k + 1), if Odd i then i else 1

theorem main :
    ∀ n : ℕ,
      mapCount n = (4 * n).factorial / (2 ^ (2 * n) * (2 * n + 1).factorial) ∧
        mapCount n = oddDoubleFact (4 * n - 1) / (2 * n + 1) := by
  sorry

end OMA.S_oeis_a035319
