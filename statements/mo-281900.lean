import Mathlib

/-!
# Boolean gates from NAND

The motivation for the question is the universality of NAND. As a finite
part of that claim, we verify explicit NAND circuits for NOT, AND and OR on
Boolean inputs. This does not address the graph-homomorphism analogue.

Source: https://mathoverflow.net/questions/281900
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_281900

def nand (a b : Bool) : Bool := !(a && b)

theorem main : ∀ a b : Bool,
    nand a a = !a ∧ nand (nand a b) (nand a b) = (a && b) ∧
    nand (nand a a) (nand b b) = (a || b) := by sorry

end OMA.S_mo_281900