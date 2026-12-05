import Mathlib

/-! # Reconstitution from reduction and tropicalization for p-adic varieties
https://mathoverflow.net/questions/296276 -/

namespace OMA.S_mo_296276

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The integral algebra of `(x-1)^2=d`, in the basis `1,x-1`. -/
abbrev Model (d : ℤ_[3]) := QuadraticAlgebra ℤ_[3] d 0

/-- Its generic and special fibers, obtained by applying the two base maps
    to the structure constants of the free rank-two presentation. -/
abbrev Generic (d : ℤ_[3]) := QuadraticAlgebra ℚ_[3] (d : ℚ_[3]) 0
abbrev Special (d : ℤ_[3]) := QuadraticAlgebra (ZMod 3) (PadicInt.toZMod d) 0

/-- Minimizing exponents for `x²-2x+1-d`, in the real-valued valuation
    `v=-log ‖·‖`. This definition is used for `d ≠ 1`. On the tropical
    hypersurface the lattice length of the interval between the extreme
    minimizing exponents is the tropical multiplicity. -/
def initialSupport (d : ℤ_[3]) (w : ℝ) : Set (Fin 3) :=
  let score : Fin 3 → ℝ := fun i =>
    -Real.log ‖(![1 - (d : ℚ_[3]), -2, 1] : Fin 3 → ℚ_[3]) i‖ + (i.val : ℝ) * w
  {i | ∀ j, score i ≤ score j}

def weightedTrop (d : ℤ_[3]) : Set (ℝ × ℕ) :=
  {p | ∃ i j : Fin 3, i ∈ initialSupport d p.1 ∧ j ∈ initialSupport d p.1 ∧ i < j ∧
    (∀ k ∈ initialSupport d p.1, i ≤ k ∧ k ≤ j) ∧ p.2 = j.val - i.val}

/-- Even integral closed subschemes of the split one-dimensional torus over
    `ℚ₃` need not be reconstructed up to `ℚ₃`-isomorphism from their integral
    reduction and weighted tropicalization. Here the torus coordinate in
    the rank-two presentation is `1 + (0,1)`. -/
theorem main :
    let a : ℤ_[3] := 3
    let b : ℤ_[3] := 6
    IsDomain (Generic a) ∧ IsDomain (Generic b) ∧
    IsUnit (⟨1, 1⟩ : Model a) ∧ IsUnit (⟨1, 1⟩ : Model b) ∧
    Nonempty (Special a ≃ₐ[ZMod 3] Special b) ∧
    weightedTrop a = {(0, 2)} ∧ weightedTrop b = {(0, 2)} ∧
    ¬ Nonempty (Generic a ≃ₐ[ℚ_[3]] Generic b) := by sorry

end OMA.S_mo_296276
