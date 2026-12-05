import Mathlib

/-!
# A symmetric-difference example in a group with torsion
The question asks whether B = xB △ yB is possible in a torsion-free group.
In the additive group ℤ/3ℤ, B = {0,1}, x = 1 and y = 2 give such an
example. This shows the equation can hold when the torsion-free condition
is dropped.

Source: https://mathoverflow.net/questions/207708
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_207708

def B : Finset (ZMod 3) := {0,1}

theorem main : B ≠ ∅ ∧
    ((B.image (fun b => 1+b)) \ (B.image (fun b => 2+b))) ∪
    ((B.image (fun b => 2+b)) \ (B.image (fun b => 1+b))) = B := by sorry

end OMA.S_mo_207708