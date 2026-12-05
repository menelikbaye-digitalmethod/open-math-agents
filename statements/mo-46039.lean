import Mathlib

/-!
# MO 46039: the curve y^2 = x^3 - x over F_5, its j-invariant and the endomorphism i

Source: https://mathoverflow.net/questions/46039
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question considers E: y^2 = x^3 - x over F_5, states that j(E) = -2 and that
i : (x,y) -> (-x, 2y) is an endomorphism with i^2 = -1 (so End contains Z[i]). This file formalizes
only these stated facts, not the polarization count asked for: (1) j = 1728 * 4a^3/(4a^3+27b^2)
with (a,b) = (-1,0) equals -2 in F_5; (2) i maps affine points of E to affine points of E, and i
applied twice is the negation (x,y) -> (x,-y); (3) E has exactly 7 affine points over F_5.
-/

namespace OMA.S_mo_46039

/-- Affine points of y^2 = x^3 - x over F_5. -/
def onE (p : ZMod 5 × ZMod 5) : Prop := p.2 ^ 2 = p.1 ^ 3 - p.1

/-- The map i(x,y) = (-x, 2y). -/
def iMap (p : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 := (-p.1, 2 * p.2)

theorem main :
    (1728 * (4 * (-1 : ZMod 5) ^ 3) * (4 * (-1 : ZMod 5) ^ 3 + 27 * 0 ^ 2)⁻¹ = -2) ∧
    (∀ p : ZMod 5 × ZMod 5, onE p → onE (iMap p) ∧ iMap (iMap p) = (p.1, -p.2)) ∧
    ((Finset.univ.filter (fun p : ZMod 5 × ZMod 5 => p.2 ^ 2 = p.1 ^ 3 - p.1)).card = 7) := by sorry

end OMA.S_mo_46039
