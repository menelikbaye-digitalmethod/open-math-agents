import Mathlib

/-!
# On Abelian Galois Covering
Source: https://mathoverflow.net/questions/207666

The numerical divisor lattice of the blowup is written in the basis
`H, E₁, E₂, E₃, E₄`. The lifts are the whole reduced inverse-image divisors.
-/
namespace OMA.S_mo_207666

abbrev DivY := Fin 5 → ℤ

def basisDiv (i : Fin 5) : DivY := fun j => if j = i then 1 else 0

def intersectionY (a b : DivY) : ℤ :=
  a 0 * b 0 - ∑ i : Fin 4, a i.succ * b i.succ

theorem main :
    ∀ (DivS : Type) [AddCommGroup DivS]
      (intersectionS : DivS →+ DivS →+ ℤ) (pull : DivY →+ DivS)
      (C₃ C₄ C_E : DivS),
      (∀ a b, intersectionS (pull a) (pull b) = 25 * intersectionY a b) →
      pull (basisDiv 0 - basisDiv 3) = C₃ →
      pull (basisDiv 0 - basisDiv 4) = C₄ →
      pull (basisDiv 4) = 5 • C_E →
      intersectionS C₃ C₄ = 25 ∧ intersectionS C₄ C_E = 5 := by sorry

end OMA.S_mo_207666
