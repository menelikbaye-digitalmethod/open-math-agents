import Mathlib

/-!
# Two-cycle of normalized cross products for an independent triple

Source: https://mathoverflow.net/questions/277648
Credit: @marcusbuffett
-/

open Matrix

namespace OMA.S_mo_277648

abbrev Vec := Fin 3 → ℝ
abbrev Triple := Fin 3 → Vec

/-- A triple together with both signs and zero. -/
def signed (v : Triple) : Set Vec :=
  {x | x = 0 ∨ ∃ i, x = v i ∨ x = -v i}

/-- The three cyclic cross products. -/
def crosses (v : Triple) : Triple := ![v 1 ⨯₃ v 2, v 2 ⨯₃ v 0, v 0 ⨯₃ v 1]

noncomputable def radius (v : Triple) : ℝ :=
  max ‖WithLp.toLp 2 (v 0)‖ (max ‖WithLp.toLp 2 (v 1)‖ ‖WithLp.toLp 2 (v 2)‖)

noncomputable def normalize (v : Triple) : Triple := (radius v)⁻¹ • v

noncomputable def step (v : Triple) : Triple := normalize (crosses v)

/-- The operation on a signed triple produces the signed cyclic cross
products, scaled by their largest Euclidean norm. Starting with any
independent triple in three dimensions, the signed configurations at
steps one and three coincide. The same first configuration is obtained
from the original triple without adjoining its negatives first. -/
theorem main :
    (∀ v : Triple,
      {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} = signed (crosses v) ∧
      {z | ∃ a ∈ signed v, ∃ b ∈ signed v, a ⨯₃ b = z} = signed (crosses v)) ∧
    (∀ v : Triple, v 0 ⬝ᵥ (v 1 ⨯₃ v 2) ≠ 0 →
      step (step (step v)) = step v) := by
  sorry

end OMA.S_mo_277648
