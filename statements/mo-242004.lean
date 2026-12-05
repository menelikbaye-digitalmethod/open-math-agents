import Mathlib

/-! # On dimension of the moduli space of abelian differentials on Riemann surfaces
Source: https://mathoverflow.net/questions/242004

Using the given stratum dimension formula (the number of distinct zeros is the
number of parts), the ambient dimension is the greatest stratum dimension,
not the sum of the stratum dimensions.
-/
namespace OMA.S_mo_242004

theorem main : ∀ g : ℕ, 2 < g →
  let d := fun p : Nat.Partition (2*g-2) => 2*g+p.parts.card-1
  IsGreatest (Set.range d) (4*g-3) ∧ 4*g-3 < ∑ p, d p := by sorry

end OMA.S_mo_242004
