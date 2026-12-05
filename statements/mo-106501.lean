import Mathlib

/-! # Leray degeneration for smooth projective morphisms and formality of families
Source: https://mathoverflow.net/questions/106501

Cohomology-ring obstruction for the smooth projective bundle P(O ⊕ O(1)) over complex P².
By the projective bundle formula the total-space algebra has basis
1,h,h²,x,hx,h²x with h³=0 and x²=hx. Restriction to a fibre kills h.
The fibre cohomology algebra has basis 1,x with x²=0. A cup-compatible
Deligne splitting would lift the constant fibre cohomology multiplicatively
(by taking global cohomology), giving a section of this restriction.
-/
namespace OMA.S_mo_106501

abbrev Total := Fin 6 → ℚ
abbrev Fibre := Fin 2 → ℚ

def cup (u v : Total) : Total :=
  ![ u 0 * v 0,
     u 0 * v 1 + u 1 * v 0,
     u 0 * v 2 + u 1 * v 1 + u 2 * v 0,
     u 0 * v 3 + u 3 * v 0,
     u 0 * v 4 + u 4 * v 0 + u 1 * v 3 + u 3 * v 1 + u 3 * v 3,
     u 0 * v 5 + u 5 * v 0 + u 1 * v 4 + u 4 * v 1 + u 2 * v 3 + u 3 * v 2 + u 3 * v 4 + u 4 * v 3 ]

def fibreCup (u v : Fibre) : Fibre := ![u 0 * v 0, u 0 * v 1 + u 1 * v 0]
def restrict (u : Total) : Fibre := ![u 0,u 3]

theorem main : ¬ ∃ s : Fibre →ₗ[ℚ] Total, Function.RightInverse s restrict ∧
    ∀ a b, s (fibreCup a b) = cup (s a) (s b) := by
  sorry
end OMA.S_mo_106501
