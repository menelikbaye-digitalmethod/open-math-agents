import Mathlib

namespace OMA.S_mo_49026
open scoped BigOperators

/-- Inverse Galois Problem...and parallelizable vector fields?
https://mathoverflow.net/questions/49026
The proposed normalization of the unit to the identity basis vector is compatible
with equivariance of the multiplication exactly for the trivial group. -/
theorem main : ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
    (∃ c : G → G → G → ℚ,
      (∀ k g h j, c (k * g) (k * h) j = c g h (k⁻¹ * j)) ∧
      (∀ g h j, c g h j = c h g j) ∧
      (∀ h j, c 1 h j = if h = j then 1 else 0) ∧
      (∀ g h k j, (∑ i, c g h i * c i k j) = ∑ i, c h k i * c g i j)) ↔
    Subsingleton G := by sorry

end OMA.S_mo_49026
