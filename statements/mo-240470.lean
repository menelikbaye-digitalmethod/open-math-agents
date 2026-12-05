import Mathlib

/-!
# Large almost abelian subgroups of permutation groups

Source: https://mathoverflow.net/questions/240470
Credit: @marcusbuffett
-/

namespace OMA.S_mo_240470

open scoped BigOperators

/-- Bounding the orbit of an ordered (m)-tuple and the size of its
abelian pointwise stabilizer gives a uniform upper bound on the order. -/
theorem main : ∀ (m n : ℕ) (_ : m < n) (G : Subgroup (Equiv.Perm (Fin n))),
    (∀ (a : Fin m ↪ Fin n) (g h : G),
      (∀ i, g.val (a i) = a i) → (∀ i, h.val (a i) = a i) → g * h = h * g) →
    Nat.card G ≤ n ^ m * 2 ^ (n - m) := by
  sorry

end OMA.S_mo_240470
