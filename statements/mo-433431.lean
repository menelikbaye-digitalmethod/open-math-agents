import Mathlib

namespace OMA.S_mo_433431

/-- Source: https://mathoverflow.net/questions/433431
Multiplication by 2 is injective on the integers, and its image is exactly
the kernel of reduction mod 2. In contrast, multiplication by 2 is not
injective on Z/2Z. This illustrates the torsion obstruction to preserving
injectivity under tensoring; tensor products and the Künneth formula are not
formalized here. -/
theorem main :
    Function.Injective (fun x : ℤ => 2*x) ∧
    (∀ x : ℤ, (x : ZMod 2) = 0 ↔ ∃ y : ℤ, x = 2*y) ∧
    ¬ Function.Injective (fun x : ZMod 2 => 2*x) := by
  sorry

end OMA.S_mo_433431